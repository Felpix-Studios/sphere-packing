"""Build directly from the checked guarded sources. Never run a shipped binary."""
from pathlib import Path
import os
import platform
import re
import shlex
import tempfile
from common import BASE, CXX, DATA, FPOPTS, PYTHON, VERIFY, execute, need, sha, write

# Strict builds only. REVIEW.md and EXCEPTIONS.md identify the earlier images.
IMAGES = {
    "guard4": ("9f99741ed35e6873d16521e4d30833440bc0fc590d647bd5f73308dfe331206b", 42720),
    "xcover": ("047febc6aec5894aedaf5033c53e56d7376167ec7de648a494b2be38d9053fa1", 97966),
}
WORKERS = {
    "guard4": ("_main:", ("thin_lower", "grad_all_faithful", "float_g_skip", "l4_v_test")),
    # Exclude cmd_check's discarded warm-up in the parent thread.
    "xcover": ("__thread_proxy.*cmd_check", ("values_of", "ubox_j", "flat_phi", "r2_lower", "th_closed", "uslabs")),
}
OPS = set(("bfi bfxil fabd fabs fadd faddp fccmp fcmeq fcmge fcmgt fcmle fcmlt fcmp fcsel "
           "fcmpe fcvtpu fcvtzs fcvtzu fdiv fmaxnm fminnm fmov fmul fneg fnmul fsqrt fsub").split())


def allowed(op):
    op = op.partition(".")[0]
    return op not in ("unknown", "udf") and (not op.startswith(("f", "vf", "bf")) or op in OPS)


def check_order(opts):
    """Reproduce the small delayed-multiply test with the worker's compiler flags."""
    listing = execute([*BASE, *opts, "-S", VERIFY/"math/order.cpp", "-o", "-"])
    order = re.findall(r"^\s*(?:bl\s+_(fe(?:clear|test)except)|(?:fmul)\s+(d\d+),)", listing, re.M)
    events = [call or "fmul" for call, _ in order]
    need(events == ["feclearexcept", "fmul", "fetestexcept"], ("exception probe order", events))
    print("PASS_EXCEPTION_ORDER", *events, flush=True)
    return events


def worker_sites(name, listing):
    """Check static call sites. Control flow and external callees need separate review."""
    worker, required = WORKERS[name]
    label = ""
    sites = {}
    for line in listing:
        if line.endswith(":"):
            label = line
        need(not re.search(r"\bmsr\s+(?:fpsr|fpcr)\b", line, re.I), "FP register write")
        if not re.search(r"\sbl\s", line):
            continue
        for call in ("feclearexcept", "fetestexcept", *required):
            if call not in line:
                continue
            if call in ("feclearexcept", "fetestexcept"):
                need(re.search(worker, label), ("exception check outside worker", label))
            elif not re.search(worker, label):
                continue
            sites.setdefault(call, []).append(line.split()[0])
    need(all(len(sites.get(k, [])) == 1 for k in ("feclearexcept", "fetestexcept")),
         ("expected one clear and test", name, sites))
    first, last = sites["feclearexcept"][0], sites["fetestexcept"][0]
    for key in required:
        need(key in sites and all(first < pc < last for pc in sites[key]), ("worker call sites", key, sites))
    print("CHECKED_WORKER_SITES", name, first, last, *required, flush=True)
    return sites


def scan(binary):
    # Require a contiguous disassembly of the whole section, not a grep of selected functions.
    for op in ("fmla.2d", "fnmadd", "bfmlalb", "fcmla", "unknown", "fmla"):
        need(not allowed(op), "failed scan control")
    image = sha(binary)
    target, count = IMAGES[binary.name]
    extent = re.findall(r"sectname __text\s+segname __TEXT\s+addr (0x\w+)\s+size (0x\w+)",
                        execute(["/usr/bin/otool", "-l", binary]))
    need(len(extent) == 1, "missing code extent")
    offset, size = (int(x, 16) for x in extent[0])
    n = 0
    label = ""
    extra = []
    listing = execute(["/usr/bin/otool", "-tvV", binary]).splitlines()
    sites = worker_sites(binary.name, listing)
    for line in listing:
        if line.endswith(":"):
            label = line
        match = re.match(r"^([0-9A-Fa-f]{16})\s+([a-z][a-z0-9.]*)(?:\s|$)", line)
        if not match:
            continue
        address, op = match.groups()
        need(int(address, 16) == offset + 4*n, ("missing instruction", address))
        if op == "fcvt":
            need(re.search(r"\bfcvt\s+d\d+, s\d+$", line), ("expected widening conversion", line))
        elif op == "frintp" and binary.name == "xcover" and "mul_ref" in label:
            # libc++ rounds a hash-table bucket count upwards in binary32.
            need(re.search(r"\bfrintp\s+s\d+, s\d+$", line), ("expected bucket size", line))
        elif not allowed(op):
            need(binary.name == "xcover" and "search_worker" in label and op in ("frintp", "fcvtps", "fcvtas"),
                 ("unreviewed instruction", address, op))
            extra.append((address, op))
        n += 1
    need(4*n == size and n > 0, "incomplete instruction scan")
    imports = execute(["/usr/bin/nm", "-u", binary])
    need(not re.search(r"\b_+(?:fma[fl]?|vf?ma\w*)\b", imports), "external fused operation")
    need(not re.search(r"\b_+fe(?:set|update|hold|raise)\w*", imports), "unreviewed fenv writer")
    if image == target:
        need(n == count, "unexpected code size")
        if binary.name == "xcover":
            need(extra == [("0000000100053140", "frintp"), ("00000001000537c4", "fcvtas")],
                 "search opcodes changed")
    print("SCANNED", binary.name, n, "instructions, no fused operations, reference image:", image == target,
          image, flush=True)
    return {"sha256": image, "instructions": n, "reference": image == target,
            "search_only": extra, "worker_sites": sites}


def build(out, require_reference):
    need(platform.system() == "Darwin" and platform.machine() == "arm64",
         "The two instruction audits require Apple Silicon macOS. Use --mode stars or --mode data elsewhere.")
    b = out / "bin"
    b.mkdir()
    version = execute([CXX, "--version"]).splitlines()[0]
    print("COMPILER", version, flush=True)
    f = VERIFY / "four"
    g = VERIFY / "five"
    m = VERIFY / "math"
    opts = ["-mcpu=native", "-ftrivial-auto-var-init=zero", "-Wall", "-Wextra", "-Werror",
            "-Wno-unused-function", "-Wno-unused-const-variable"]
    order_probe = check_order(opts)
    # Homebrew may have an alternate prefix. Use the explicit FLINT include directory.
    flint = execute(["pkg-config", "--variable=includedir", "flint"]).strip()
    lib = shlex.split(execute(["pkg-config", "--cflags", "--libs", "flint", "mpfr", "gmp"]))
    lib = list(dict.fromkeys(["-I" + str(Path(flint) / "flint"), *lib]))
    src4 = [f / name for name in ("floatg.cpp", "grad.cpp", "l4_arb.cpp", "observer4.cpp", "thin.cpp")]
    execute([*BASE, *opts, "-Wno-unused-parameter", *src4, *lib, "-o", b/"guard4"], verbose=True)
    files = {p.stem: p for p in (g/"src").rglob("*.cpp")}
    order = "tm4 c5 stubs flat5 thin5 grad5 c5u xcover".split()
    need(set(files) == set(order), "five-site source inventory")
    objects = []
    for key in order:
        obj = b / (key + ".o")
        execute([*BASE, *opts, "-DL5N_STUBS=0", "-DL5N_GFAST=1", "-I"+str(g),
                 "-c", files[key], "-o", obj], verbose=True)
        objects.append(obj)
    execute([CXX, *objects, "-o", b/"xcover"], verbose=True)
    signed = {key: scan(b/key) for key in IMAGES}
    execute([*BASE, *opts, "-I"+str(g/"src"), m/"helpers.cpp", b/"thin5.o", b/"c5u.o",
             b/"tm4.o", "-o", b/"helpers"], verbose=True)
    for name, src, libs in [
            ("tree4", f/"tree4.cpp", []), ("intervals", f/"intervals.cpp", ["-lsqlite3", "-lz"]),
            ("domains", f/"domains.cpp", []), ("mass", g/"mass.cpp", []), ("decode", g/"decode.cpp", [])]:
        execute([*BASE, "-Wall", "-Wextra", "-Werror", src, *libs, "-o", b/name], verbose=True)
    execute([CXX, "-std=c++20", "-O2", *FPOPTS, *opts[:2], "-I"+str(f),
             "-I"+str(g/"src/l5n/tm2"), "-I"+str(g/"src/l5/tm"), m/"probe.cpp", *lib,
             "-o", b/"probe"], verbose=True)
    images = {p.name:sha(p) for p in b.iterdir() if p.is_file() and p.suffix != ".o"}
    for key, report in signed.items():
        need(images[key] == report["sha256"], "image changed during scan")
    result = dict(images=images, guarded=signed, compiler=version, fp_options=FPOPTS, order_probe=order_probe,
                  libraries=execute(["pkg-config", "--modversion", "flint", "mpfr", "gmp", "yyjson", "libzstd"]).splitlines())
    write(out/"build.json", result)
    if require_reference:
        need(all(v["reference"] for v in signed.values()), "guarded binary differs from the reference build")
    return result


def exception_controls(out):
    # Root 84 makes three serial Arb calls and raises only FE_UNDERFLOW.
    # The five-site fixture makes five determinant calls and inherits one exclusion.
    b = out/"bin"
    fixture = DATA/"five/controls/t03"
    five = [b/"xcover", "check", fixture/"task.txt", fixture, 1]
    execute(five, tail="CHECK PASSED tasks 1: every branch closed and every recorded predicate reproduced")
    with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
        execute([b/"guard4", tmp, 84, 85], tail="GUARDED 84 85 77 1")
        need((Path(tmp)/"index.txt").read_bytes() == (DATA/"four/index.txt").read_bytes().splitlines(True)[84],
             "unexpected four-site exception control baseline")
    # Darwin arm64 FE_INVALID, FE_DIVBYZERO, FE_OVERFLOW, FE_UNDERFLOW = 1, 2, 4, 8.
    for op, bit in (("invalid", 1), ("divzero", 2), ("overflow", 4)):
        env = dict(os.environ, D4_TEST_FENV=op)
        with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
            err = f"root 84 guard 0 flags {bit | 8}\nreject floating guard\n"
            execute([b/"guard4", tmp, 84, 85], rc=2, env=env, error=lambda s: s == err)
        err = f"REJECT worker 0 flags {bit} scale 0\n"
        text = execute(five, rc=1, env=env, error=lambda s: s == err, tail="CHECK FAILED")
        need("PS 2 S 1 slab calls 5 failed 1000000000 " in text, "incomplete five-site exception control")
    print("PASS_EXCEPTION_CONTROLS workers=2 rejected=6 underflow=allowed", flush=True)


def arithmetic(out):
    b = out/"bin"
    for name, footer in [
            ("controls", "PASS determinant monomials, six exact Schur identities and all shift coefficients"),
            ("scalars", "PASS_GLUE incidences projection middle tangent rejected=5"),
            ("identities", "PASS_SYMBOLIC solid_angle=2 origins=5 minors=10 inverse=2"),
            ("lattice_control", "PASS_LATTICE_CONTROL sites=49 holes=24 contact_cells=96 volume=8 rejected=7")]:
        execute([*PYTHON, "-I", VERIFY/"math"/(name+".py")], tail=footer, verbose=True)
    execute([b/"probe"], tail="PASS orthant 1/9, exact regular control, domain, strict sign, both analytic branches and cuts",
            verbose=True)
    execute([b/"helpers"], tail="PASS_HELPERS5 radius=8/5-down counts=1..4 rejected=5", verbose=True)
    exception_controls(out)
    fixture = out/"bad-domain"
    for value in (b"1.5", b"V", b"t", b"0", b"\x80", b"Z", b"?", b"\x00"):
        fixture.write_bytes(value)
        execute([b/"domains", fixture], rc=2, error=lambda s:s.startswith("REJECT "))
    fixture.unlink()
    execute([b/"domains", DATA/"four/trace.bin"], verbose=True,
            tail="PASS_DOMAINS4 nodes=12242616 outside=275473 whole=796201 empty=0 regular=1 unary=424 binary=6119048")
    print("PASS_ARITHMETIC_AND_DOMAINS", flush=True)
