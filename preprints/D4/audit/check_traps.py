"""Repeat the cell calculations with synchronous fatal traps on Darwin arm64.

Use the successful strict run for comparison. The temporary worker sources
add two calls around each traversal. No decision or reader code changes.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import shlex
import signal
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE.parent / "data/verify"), str(HERE)]
from common import BASE, DATA, VERIFY, execute, need, read, sha, write
from check_flags import FLAGS, reference
from build import worker_sites
import four
import five


def instrument(source, dest, last):
    text = source.read_text()
    first = ("if(control)" if source.suffix == ".cpp" else "if (control)") + " exception_control(control);"
    need(text.count(first) == text.count(last) == 1 and text.index(first) < text.index(last),
         ("unexpected worker source", source))
    for marker, call in ((first, "fatal_traps::enable(control != nullptr);"),
                         (last, "fatal_traps::check();")):
        indent = text[:text.index(marker)].rsplit("\n", 1)[-1]
        need(not indent.strip(), "expected a separate statement")
        text = text.replace(marker, call + "\n" + indent + marker)
    dest.write_text(text)


def compile_workers(out):
    b, f, g = out / "bin", VERIFY / "four", VERIFY / "five"
    flags = [*BASE, "-mcpu=native", "-ftrivial-auto-var-init=zero", "-Wall", "-Wextra",
             "-Werror", "-Wno-unused-function", "-Wno-unused-const-variable"]
    with TemporaryDirectory(dir=out / "tmp") as tmp:
        src = Path(tmp)
        instrument(f / "observer4.cpp", src / "observer4.cpp", "int flags=std::fetestexcept")
        instrument(g / "xrun.hpp", src / "xrun.hpp", "const int fatal = fetestexcept")
        # xcover.cpp includes xdrive.hpp, which includes the local xrun.hpp.
        (src / "xdrive.hpp").write_bytes((g / "xdrive.hpp").read_bytes())
        inc = ["-include", HERE / "fatal_traps.hpp"]
        flint = execute(["pkg-config", "--variable=includedir", "flint"]).strip()
        libs = shlex.split(execute(["pkg-config", "--cflags", "--libs", "flint", "mpfr", "gmp"]))
        execute([*flags, *inc, "-Wno-unused-parameter", "-I", f, f / "floatg.cpp", f / "grad.cpp",
                 f / "l4_arb.cpp", src / "observer4.cpp", f / "thin.cpp", "-I" + flint + "/flint",
                 *libs, "-o", b / "guard4"], verbose=True)
        files = {p.stem: p for p in (g / "src").rglob("*.cpp")}
        order = "tm4 c5 stubs flat5 thin5 grad5 c5u xcover".split()
        need(set(files) == set(order), "unexpected five-site inventory")
        execute([*flags, *inc, "-DL5N_STUBS=0", "-DL5N_GFAST=1", "-I", src, "-I", g,
                 *(files[k] for k in order), "-o", b / "xcover"], verbose=True)
    for name, src, libs in [
        ("tree4", f / "tree4.cpp", []), ("intervals", f / "intervals.cpp", ["-lsqlite3", "-lz"]),
        ("mass", g / "mass.cpp", []), ("decode", g / "decode.cpp", [])
    ]:
        execute([*BASE, "-Wall", "-Wextra", "-Werror", src, *libs, "-o", b / name])


def inspect(binary, original):
    def listing(path):
        lines = execute(["/usr/bin/otool", "-tvV", path]).splitlines()
        extent = re.findall(r"sectname __text\s+segname __TEXT\s+addr (0x\w+)\s+size (0x\w+)",
                            execute(["/usr/bin/otool", "-l", path]))
        need(len(extent) == 1, "code extent")
        start, size = (int(v, 16) for v in extent[0])
        ops = [m.groups() for s in lines if (m := re.match(
            r"^([0-9A-Fa-f]{16})\s+([a-z][a-z0-9.]*)(?:\s|$)", s))]
        need(4 * len(ops) == size and all(int(pc, 16) == start + 4 * i
                                         for i, (pc, _) in enumerate(ops)), "missing instruction")
        imports = set(execute(["/usr/bin/nm", "-u", path]).split())
        need(all(op not in ("unknown", "udf") for _, op in ops), "unidentified instruction")
        # Compare in address order, including widths, immediates and conditions.
        # Adding the checks can change which physical register holds a value.
        sequence = [re.sub(r"\b([bhsdqvwx])[0-9]+\b", r"\1", line.split(None, 1)[1])
                    for line in lines if re.match(r"^[0-9A-Fa-f]{16}\s+(?:f|vf|bf)", line)]
        return lines, imports, sequence, len(ops)

    lines, imports, fp, count = listing(binary)
    _, old_imports, old_fp, _ = listing(original)
    need(fp and fp == old_fp, "changed floating-point instruction sequence")
    added = imports - old_imports
    need(added <= {"_fegetenv", "_fesetenv", "_sigaction", "__exit"}, ("new imports", added))
    sites = worker_sites(binary.name, lines)

    def calls(symbol):
        return [line.split()[0] for line in lines if re.search(r"\sbl\s.*\b_" + symbol + r"\b", line)]
    set_env, get_env = calls("fesetenv"), calls("fegetenv")
    need(len(set_env) == 1 and len(get_env) == 3, ("control sites", set_env, get_env))
    begin, end = sites["feclearexcept"][0], sites["fetestexcept"][0]
    need(begin < get_env[0] < set_env[0] < get_env[1] < get_env[2] < end,
         ("control order", sites, set_env, get_env))
    for call, addresses in sites.items():
        if call not in ("feclearexcept", "fetestexcept"):
            need(all(get_env[1] < pc < get_env[2] for pc in addresses), ("unguarded call", call))
    return dict(sha256=sha(binary), worker=sites, set_env=set_env, get_env=get_env,
                instructions=count, fp=Counter(s.split()[0] for s in fp))


def controls(out):
    b = out / "bin"
    fixture = DATA / "five/controls/t03"
    for name, bit in FLAGS.items():
        env = dict(os.environ, D4_TEST_FENV=name)
        with TemporaryDirectory(dir=out / "tmp") as tmp:
            for cmd in ([b / "guard4", tmp, 84, 85],
                        [b / "xcover", "check", fixture / "task.txt", fixture, 1]):
                need(not execute(cmd, rc=80 + bit, env=env), ("expected immediate trap", cmd))
    print("PASS_TRAP_CONTROLS workers=2 immediate=6", flush=True)


def run(source, out, jobs, complete):
    original = reference(source, complete)
    for var in ("D4_TEST_FENV", "XCOVER_DUMP", "DYLD_INSERT_LIBRARIES",
                "DYLD_LIBRARY_PATH", "DYLD_FRAMEWORK_PATH"):
        os.environ.pop(var, None)
    out.mkdir(parents=True)
    for sub in ("bin", "tmp"):
        (out / sub).mkdir()
    inputs = [Path(__file__), HERE / "fatal_traps.hpp", HERE / "check_flags.py"]
    code = {p.name: sha(p) for p in inputs}
    compile_workers(out)
    audit = {name: inspect(out / "bin" / name, source / "bin" / name)
             for name in ("guard4", "xcover")}
    binaries = {p.name: sha(p) for p in (out / "bin").iterdir()}
    write(out / "build.json", dict(audit=audit, binaries=binaries, sources=code))
    controls(out)
    a = four.run(out, jobs, complete)
    b = five.run(out, jobs, complete)
    if complete:
        base = read(source / "result.json")
        need(a == base["four"] and all(b[k] == base["five"][k] for k in
             ("full", "units", "decoded", "walk_bytes")), "different coverage")
    need(reference(source, complete) == original and code == {p.name: sha(p) for p in inputs}
         and binaries == {p.name: sha(p) for p in (out / "bin").iterdir()}, "changed files")
    write(out / "result.json", dict(original=original, build=sha(out / "build.json"), four=a, five=b))
    print(f"PASS_TRAPS decisions={a['decisions']} underflow={a['underflow_roots']} "
          f"units={b['units']} records={b['decoded']['records']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("source", type=Path, help="successful strict replay directory")
    parser.add_argument("--out", type=Path, required=True, help="new diagnostic directory")
    parser.add_argument("--jobs", choices=("1", "2", "3", "4"), default="1")
    parser.add_argument("--all", action="store_true", help="repeat both complete covers")
    args = parser.parse_args()
    target = args.out.resolve()
    if target.exists() or any(target.is_relative_to(d) for d in (VERIFY, DATA, args.source.resolve())):
        parser.error("use a new directory outside the inputs and the original replay")
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    run(args.source.resolve(), target, int(args.jobs), args.all)
