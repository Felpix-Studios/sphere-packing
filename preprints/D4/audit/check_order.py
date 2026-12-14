"""Check normal worker paths in six specific Darwin arm64 images.

Input directories contain bin/guard4 and bin/xcover. The analysis treats
ordinary calls as returning to the next instruction. It checks the use
of the flag masks, without modelling callee internals, C++ unwinding,
or the effect of an arithmetic instruction on flags.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "data/verify"))
from common import execute, need, sha
from build import IMAGES

BUILDS = {
    "original": ("955b1244d27dd2814f4f4a67cc998958bc5dee0b43552e1e78708f45b5b95ba3",
                 "b47eb95c21a2b6799d50bb9270cbf1c91a32514de003dfb4454568097209cdab"),
    "strict": (IMAGES["guard4"][0], IMAGES["xcover"][0]),
    "traps": ("468cee62b6d668c6938e470672e9552b1c3b3c78985ad024eb7b165b90e489b9",
              "fb33a8a5e6b65ba8f6e340f43d71ce2252355fd5a362c2633a5c082c488e7710"),
}
NORETURN = {"___cxa_throw", "___stack_chk_fail", "_abort", "__exit", "__Unwind_Resume"}
FOUR = "thin_lower grad_all_faithful GradC1 edge_fast float_g_skip l4_v_test recordE".split()
FIVE = "tobox tri_prune sym_prune values_of ubox_j l5n2fu flat_phi r2_lower th_closed gram_empty uslabs".split()


def worker(path, four):
    active = False
    lines = {}
    for line in execute(["/usr/bin/otool", "-tvV", path]).splitlines():
        if line.endswith(":"):
            active = line == "_main:" if four else "__thread_proxy" in line and "cmd_check" in line
        elif active:
            pc, inst = line.split(None, 1)
            lines[int(pc, 16)] = " ".join(inst.split())
    need(lines and list(lines) == list(range(min(lines), max(lines) + 4, 4)), "missing code")
    return lines


def dispatch(lines, pc, path):
    # The compiler dispatches on the byte minus ASCII '0'. Read the actual
    # offsets, including unused entries. These thin images map __TEXT at
    # virtual address 0x100000000 with file offset zero.
    need(lines[pc] == "br x8" and lines[pc-44] == "sub w10, w9, #0x30"
         and lines[pc-40] == "cmp w10, #0x28" and lines[pc-36].startswith("b.hi ")
         and lines[pc-20].startswith("adrp x12, ") and lines[pc-16].startswith("add x12, x12, #")
         and lines[pc-12].startswith("adr x8, #") and lines[pc-8] == "ldrb w11, [x12, x10]"
         and lines[pc-4] == "add x8, x8, x11, lsl #2", "unrecognized dispatch")
    addr = int(lines[pc-20].split("; ")[-1], 16) + int(lines[pc-16].split("#")[1], 0)
    base = pc - 12 + int(lines[pc-12].split("#")[1], 0)
    start = addr - 0x100000000
    table = path.read_bytes()[start:start+41]
    targets = [base + 4 * i for i in table]
    need(start >= 0 and len(targets) == 41 and len(set(targets)) == 10
         and targets[32] == targets[35] and set(targets) <= lines.keys(), "bad switch table")
    return set(targets)


def graph(lines, path, four):
    branches = [pc for pc, inst in lines.items() if inst.startswith("br ")]
    need(len(branches) == (0 if four else 1), "unknown indirect branch")
    edges = {}
    for pc, inst in lines.items():
        op = inst.split()[0]
        target = inst.split()[-1]
        # A four-site "reject" message on stderr itself fails the driver.
        reject = four and target == "_fprintf" and 'literal pool for: "reject %s' in lines[pc-4]
        if op in ("ret", "brk") or (op == "bl" and
                (reject or target in NORETURN or "__throw_length_error" in target)):
            edges[pc] = set()
        elif op == "br":
            edges[pc] = dispatch(lines, pc, path)
        elif op == "b":
            edges[pc] = {int(target, 16)}
        elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            edges[pc] = {pc + 4, int(target, 16)}
        else:
            need(not op.startswith(("br", "ret", "blra", "eret")), ("control flow", inst))
            edges[pc] = {pc + 4}
        need(edges[pc] <= lines.keys(), ("edge leaves worker", inst))
    return edges


def check_failures(lines, edges, stages, four, mode, publish):
    """Verify the branches on clear failure, fatal bits and FPCR readback."""
    predecessors = defaultdict(set)
    for pc, targets in edges.items():
        for target in targets:
            predecessors[target].add(pc)
    for pc in (stages[0], stages[-1]):
        need(predecessors[pc] == {pc - 4}, "jump around a mask load")

    def reject(pc, pattern):
        need(lines[pc].startswith(pattern), ("bad test", lines[pc]))
        target = int(lines[pc].split()[-1], 16)
        need(edges[pc] == {pc + 4, target}, "unexpected branch")
        todo = [pc + 4 if pattern.startswith("cbz") else target]
        seen = set()
        while todo:
            at = todo.pop()
            if at in seen:
                continue
            seen.add(at)
            need(at not in stages and at != publish and lines[at] != "ret",
                 ("failure can reach further checks or success", hex(at)))
            todo.extend(edges[at])

    clear, test = stages[0], stages[-1]
    skip = 4 if lines[clear+4] == "fmov d8, #2.00000000" else 0
    reject(clear + 4 + skip, "cbz w0, " if four else "cbnz w0, ")
    # ARM64 returns the flag mask in w0. The four-site worker ignores
    # underflow here. Both workers OR in the separate scale warning.
    if four:
        if mode == "original":
            mask, result, scale = test + 8, "w8", "w9"
        else:
            mask, result, scale = test + 16, "w9", "w8"
        need(lines[mask] == f"and {result}, w0, #0xfffffff7", "underflow mask")
        need(lines[mask+4] == f"orr {result}, {scale}, {result}", "four-site guard")
        decision = mask + 8
    else:
        decision = test + (16 if mode == "traps" else 20)
        result = "w9"
        need(lines[decision-4] == "orr w9, w0, w8", "five-site guard")
    need(all(lines[pc].startswith(("ldr ", "mov ", "and ", "orr ")) and
             not re.match(r"\w+ [xw]0,", lines[pc]) for pc in range(test+4, decision, 4)),
         "flag result clobbered")
    reject(decision, f"cbnz {result}, ")
    if mode == "traps":
        first, set_env, before, after = stages[1:-1]
        need(lines[first+12] == "orr x8, x8, #0x700", "trap mask")
        for pc in (first, set_env):
            reject(pc + 4, "cbnz w0, ")
        for pc in (before, after):
            if lines[pc+4] == "mov x8, x0":
                reject(pc + 12, "cbnz w8, ")
                compare = pc + 20
            else:
                reject(pc + 8, "cbnz w0, ")
                compare = pc + 16
            need(lines[compare] == "cmp x8, #0x700", "missing control register check")
            reject(compare + 4, "b.ne ")


def check(path, four, mode):
    lines = worker(path, four)
    edges = graph(lines, path, four)
    calls = {pc: inst.split()[-1] for pc, inst in lines.items() if inst.startswith("bl ")}
    stages = [pc for pc, fn in calls.items() if fn in
              ("_feclearexcept", "_fegetenv", "_fesetenv", "_fetestexcept")]
    extra = ["_fegetenv", "_fesetenv", "_fegetenv", "_fegetenv"] if mode == "traps" else []
    need([calls[pc] for pc in stages] == ["_feclearexcept", *extra, "_fetestexcept"], "calls")
    clear, test = stages[0], stages[-1]
    lo, hi = stages[-3:-1] if extra else stages
    need(lines[clear-4] == "mov w0, #0x9f" and
         lines[test-4] == ("mov w0, #0xf" if four else "mov w0, #0x7"), "flag masks")
    writes = [pc for pc, inst in lines.items() if
              (calls.get(pc) == "_fwrite" if four else inst == "ret")]
    need(len(writes) == 1, "expected a unique write or return")
    publish = writes[0]
    check_failures(lines, edges, stages, four, mode, publish)
    numeric = set()
    for tag in FOUR if four else FIVE:
        found = {pc for pc, fn in calls.items() if tag in fn}
        need(found, ("missing call", tag))
        numeric.update(found)
    # Include inline floating-point code and both signed and unsigned
    # conversions. The four-site probes, integer box initialization and
    # post-test diagnostics outside this range are reviewed separately.
    fp = {pc for pc, inst in lines.items() if inst.startswith(("f", "scvtf", "ucvtf"))}
    need(four or all(lo < pc < hi for pc in fp), "five-site arithmetic outside traversal")
    guarded = numeric | {pc for pc in fp if lo < pc < hi}
    need(not any(lo < pc < hi and s.startswith("blr ") for pc, s in lines.items()),
         "indirect call in the numerical loop")
    # Each instruction is explored once for each possible number of
    # completed environment calls. Reset only on publication of a root.
    def explore():
        todo = [(min(lines), 0)]
        seen = defaultdict(set)
        while todo:
            pc, stage = todo.pop()
            if stage in seen[pc]:
                continue
            seen[pc].add(stage)
            if pc in guarded:
                need(stage == stages.index(lo) + 1, ("unguarded arithmetic", hex(pc)))
            if pc in stages:
                need(stage == stages.index(pc), ("missed or repeated call", hex(pc)))
                stage += 1
            if pc == publish:
                need(stage == len(stages), "publication without complete checks")
                stage = 0
            if lines[pc] == "ret":
                need(stage == 0, "return with incomplete checks")
            todo.extend((to, stage) for to in edges[pc])
        need(guarded | set(stages) | {publish} <= seen.keys(), "unreachable arithmetic or test")
        return len(seen)

    count = explore()
    # Each invented bypass must fail even though the instruction addresses
    # and their ordering in the listing have not changed.
    for start, end in [(min(lines), min(numeric)), (min(numeric), publish)]:
        need(end not in edges[start], "bad control")
        edges[start].add(end)
        try:
            explore()
        except ValueError as exc:
            need("unguarded arithmetic" in str(exc) or "publication without" in str(exc), exc)
        else:
            raise ValueError("accepted a bypass")
        finally:
            edges[start].remove(end)
    print("PASS_ORDER", mode, path.name, "reachable", count, "guarded", len(guarded),
          "calls", len(numeric), "bypasses_rejected", 2)


def inspect(folder):
    paths = [folder / "bin" / name for name in ("guard4", "xcover")]
    key = tuple(sha(p) for p in paths)
    need(key in BUILDS.values(), ("unrecognized images", key))
    mode = next(k for k, v in BUILDS.items() if v == key)
    for path in paths:
        check(path, path.name == "guard4", mode)
    need(tuple(sha(p) for p in paths) == key, "changed executable")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", nargs="+", type=Path)
    for run in parser.parse_args().run:
        inspect(run.resolve())
