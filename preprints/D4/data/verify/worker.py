"""Run one isolated replay. The caller checks both this receipt and the exit code."""
import os
from pathlib import Path
import platform
import sys
import tempfile
import time
from common import ROOT, need, read, sha, verify_files, write
import build
import five
import four
import stars


def run(out, mode, workers, strict):
    need(__debug__ and Path.cwd() == ROOT and 1 <= workers <= 6 and
         mode in {"data", "stars", "quick", "cells", "full"}, "bad worker arguments")
    first = verify_files()
    print("PASS_FILES", first, flush=True)
    report = dict(mode=mode, manifest=first, python=platform.python_version(),
                  system=platform.platform(), workers=workers)
    results = {}
    start = time.monotonic()
    if mode == "data":
        with tempfile.TemporaryDirectory(dir=out/"tmp") as temp:
            stars.unpack(Path(temp))
        four.reference()
        rows, _, parts = five.inventory()
        for row in rows:
            five.unpack(row, parts)
        print("PASS_DATA_TABLES roots4=4096 units5=1084", flush=True)
    if mode in ("stars", "full", "quick"):
        star = stars.run(out, mode != "quick")
        if mode != "quick":
            need(set(star) == set(stars.STAGES), "incomplete local check")
            results.update(star)
    if mode in ("cells", "full", "quick"):
        meta = build.build(out, strict)
        identical = all(item["reference"] for item in meta["guarded"].values())
        report.update(reference=identical, build=sha(out/"build.json"))
        build.arithmetic(out)
        results["arithmetic"] = True
        report["four"] = four.run(out, workers, mode != "quick")
        report["five"] = five.run(out, workers, mode != "quick")
        if mode != "quick":
            need(report["four"]["full"] and report["four"]["decisions"] == 12242616
                 and report["five"]["full"] and report["five"]["decoded"] == five.EXPECTED
                 and report["five"]["walk_bytes"] == 3155341352, "incomplete numerical replay")
            results.update(four=True, five=True, decode=True)
        for name, expected in meta["images"].items():
            need(sha(out/"bin"/name) == expected, "image changed " + name)
        need(sha(out/"build.json") == report["build"], "build report changed")
    expected = {"stars": 4, "cells": 4, "full": 8, "quick": 1, "data": 0}[mode]
    need(len(results) == expected and first == verify_files(), "changed inputs or missing group")
    if mode in ("stars", "full"):
        for stage, count in stars.STAGES.items():
            d = out/stage
            events = read(d/"local.json")["events"]
            need(len(events) == count and sha(d/"local.json") == results[stage] and
                 all(sha(d/f"event-{i:02d}.json") == h for i,h in enumerate(events, 1)), stage)
    report.update(groups=results, seconds=time.monotonic()-start)
    write(out/"result.json", report)
    print("FINISHED", mode, expected, sha(out/"result.json"), flush=True)


if __name__ == "__main__":
    need(len(sys.argv) == 5 and sys.argv[4] in ("0", "1"), "use check.py")
    run(Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4] == "1")
