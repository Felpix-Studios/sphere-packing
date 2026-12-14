"""Compare complete replay receipts with the shared witnesses.

Run after the corresponding commands have exited zero. This reads the
outputs, without executing a binary or recomputing any numerical sign.
"""
import argparse
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE.parent / "data/verify"), str(HERE)]
from common import ROOT, FPOPTS, digest, natural, need, read, sha, verify_files
from check_order import BUILDS
import five
import four
import stars

ORIGINAL = "dcf95afa2416e3e4dd3020568a982c0a2a776e76607c8eb36ca9900e25e93174"
# SHA-256 of the 72 complete data/ lines shared by both reference manifests.
WITNESSES = "91ca6dc0bcbf5cedd0c3680aa8e41c5ef02a55e5195b6e2a387860e43598a719"


def same(actual, expected, label):
    # Reject fractional counters and booleans even when they compare equal to ints.
    def encode(x):
        return json.dumps(x, sort_keys=True, allow_nan=False)
    need(encode(actual) == encode(expected), label)


def duration(t):
    need(type(t) in (int, float) and math.isfinite(t) and t > 0, "elapsed time")


def full_run(out, result, build, mode, manifest):
    state = read(out / "status.json")
    receipt = sha(out / "result.json")
    same(state["child_exit"], 0, "worker exit")
    need(state["state"] == "passed" and state["reason"] is None and state["result"] == receipt
         and state["footer"] == "PASS_D4_FULL groups=8 manifest=" + manifest, "controller")
    need(result["mode"] == "full" and result["reference"] is True and result["manifest"] == manifest,
         "full reference replay required")
    duration(state["elapsed"])
    duration(result["seconds"])
    lines = (out / "run.log").read_text().splitlines()
    need(lines[0] == "PASS_FILES " + manifest and lines[-1] == "FINISHED full 8 " + receipt,
         "run log")
    expected = ["PASS_ARITHMETIC_AND_DOMAINS", "L4 COMPLETE TILING 0 4096",
                "PASS_REPEAT_FOUR roots=4096 visits=12242616",
                "PASS_REPEAT_FIVE roots=41959 tasks=42952 records=16888790",
                "PASS_DECODE readers=2 units=1084 walk_bytes=3155341352"]
    if mode == "strict":
        same(build["fp_options"], FPOPTS, "compiler flags")
        same(build["order_probe"], ["feclearexcept", "fmul", "fetestexcept"], "order probe")
        expected += ["PASS_EXCEPTION_ORDER feclearexcept fmul fetestexcept",
                     "PASS_EXCEPTION_CONTROLS workers=2 rejected=6 underflow=allowed"]
    need(all(lines.count(s) == 1 for s in expected), "missing or repeated stage")
    groups = dict(arithmetic=True, four=True, five=True, decode=True)
    for stage, count in stars.STAGES.items():
        index = out / stage / "local.json"
        groups[stage] = sha(index)
        local = read(index)
        need(local["mode"] == stage and len(local["events"]) == count, stage)
        for i, h in enumerate(local["events"], 1):
            event = out / stage / f"event-{i:02d}.json"
            need(sha(event) == h, event)
            same(read(event)["exit"], 0, event)
        footer = f"PASS_LOCAL_REPEAT {stage} {count} {groups[stage]}"
        need((out / (stage + ".txt")).read_text().splitlines()[-1] == footer, stage)
    same(result["groups"], groups, "local and numerical groups")


def compare(out, mode, reference, inventory):
    result = read(out / "result.json")
    build = read(out / "build.json")
    need(result["build"] == sha(out / "build.json"), "changed build record")
    names = {"guard4", "xcover", "tree4", "intervals", "mass", "decode"}
    if mode == "traps":
        need(result["original"] == reference, "different strict run")
        sources = ("check_traps.py", "check_flags.py", "fatal_traps.hpp")
        same(build["sources"], {s: sha(HERE / s) for s in sources}, "trap sources")
        images = build["binaries"]
    else:
        full_run(out, result, build, mode, reference)
        names.update(("domains", "probe"))
        if mode == "strict":
            names.add("helpers")
        images = build["images"]
    same(images, {n: sha(out / "bin" / n) for n in names}, "changed binary")
    need((images["guard4"], images["xcover"]) == BUILDS[mode], "worker identities")

    lines, trace, offsets, under = inventory[0]
    totals = dict(full=True, groups=128, decisions=len(trace))
    if mode != "original":
        totals["underflow_roots"] = under[-1]
    same(result["four"], totals, "four-site totals")
    path = out / "four"
    starts = range(0, 4096, 32)
    need({f.name for f in path.glob("*.json")} == {f"{i:04d}.json" for i in starts}, "root groups")
    for i in starts:
        j = i + 32
        row = read(path / f"{i:04d}.json")
        duration(row.pop("seconds"))
        need(row.pop("trace") == digest(trace[offsets[i]:offsets[j]]), ("decision bytes", i))
        if mode != "original":
            same(row.pop("underflow_roots"), under[j] - under[i], ("underflow count", i))
        # The original format stored the diagnostic bit in the index only.
        same(row, dict(first=i, end=j, decisions=offsets[j]-offsets[i],
                       index=digest(b"".join(lines[i:j]))), ("root index", i))

    units = inventory[1]
    path = out / "five"
    need({f.name for f in path.glob("*.json")} == {u["id"] + ".json" for u in units}, "unit list")
    scratch = result["five"].pop("scratch")
    need(natural(scratch) and 0 < scratch <= 575 << 20, "scratch")
    same(result["five"], dict(full=True, units=len(units), decoded=five.EXPECTED,
                              walk_bytes=sum(u["walksize"] for u in units)), "five-site totals")
    for u in units:
        row = read(path / (u["id"] + ".json"))
        duration(row.pop("seconds"))
        five.checked(row.pop("log"), u["counts"])
        target = {k: u[k] for k in ("id", "counts", "tasks", "records", "walk")}
        same(row, dict(target, bytes=u["walksize"]), ("unit", u["id"]))
    print("MATCH", mode, "decisions", len(trace), "index", len(lines), "underflow", under[-1],
          "units", len(units), "records", five.EXPECTED["records"])


def check_flags(path, inventory):
    under = inventory[0][3]
    expected = {f"root {i} underflow {under[i+1]-under[i]}" for i in range(4096)}
    expected.update(f"unit {u['id']} records {u['counts']['records']}" for u in inventory[1])
    lines = path.read_text().splitlines()
    need(len(lines) == 5181 and lines[-1] == "PASS_FLAGS roots=4096 units=1084 rejections=15540"
         and set(lines[:-1]) == {"REJECTED invalid divzero overflow " + s for s in expected},
         "incomplete, duplicated or incorrect negative controls")
    print("MATCH flags rejections", 3 * len(expected))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("strict", type=Path, help="successful strict full replay directory")
    parser.add_argument("--original", type=Path, help="optional archived December 13 full replay")
    parser.add_argument("--traps", type=Path, help="output directory from check_traps.py --all")
    parser.add_argument("--flags", type=Path, help="stdout from check_flags.py --all")
    args = parser.parse_args()
    manifest = verify_files()
    lines = (ROOT / "SHA256SUMS").read_bytes().splitlines(keepends=True)
    data = [line for line in lines if b"  data/" in line]
    need(len(data) == 72 and digest(b"".join(data)) == WITNESSES, "changed witnesses")
    inventory = four.reference(), five.inventory()[0]
    compare(args.strict, "strict", manifest, inventory)
    if args.original:
        compare(args.original, "original", ORIGINAL, inventory)
    if args.traps:
        compare(args.traps, "traps", sha(args.strict / "result.json"), inventory)
    if args.flags:
        check_flags(args.flags, inventory)
    print("PASS_REPLAY_COMPARISON")
