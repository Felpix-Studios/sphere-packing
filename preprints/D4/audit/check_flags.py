"""Exercise fatal exception flags in the strict reference images.

By default use two roots and one unit. With --all, use every input of a
successful full or cells replay. This diagnostic produces no proof signs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import signal
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "data/verify"))
from common import execute, need, read, sha, verify_files
from build import IMAGES
import five
import four

# Darwin arm64 FE_INVALID, FE_DIVBYZERO and FE_OVERFLOW.
FLAGS = {"invalid": 1, "divzero": 2, "overflow": 4}


def reference(out, complete):
    state = read(out / "status.json")
    result = read(out / "result.json")
    manifest = verify_files()
    need(state["state"] == "passed" and type(state["child_exit"]) is int and
         state["child_exit"] == 0 and state["result"] == sha(out / "result.json"),
         "expected a successful replay")
    modes = ("cells", "full") if complete else ("quick", "cells", "full")
    need(result["mode"] in modes and result["manifest"] == manifest and
         result["reference"] is True and result["build"] == sha(out / "build.json"),
         "wrong mode, manifest or build")
    images = read(out / "build.json")["images"]
    for name, (digest, _) in IMAGES.items():
        need(sha(out / "bin" / name) == images[name] == digest, "changed image " + name)
    return state["result"]


def check_counts(text, c):
    # A single worker adds 10^9 at the exception check. Any earlier
    # predicate failure or premature exit must fail this diagnostic.
    head = (f"records {c['records']} sym {c['0']} out {c['1']} V {c['2']} U01 0 "
            f"F01 {c['4']} TH {c['5']} G {c['6']} PS {c['P']} S {c['S']} "
            f"slab calls {c['calls']} failed 1000000000 ")
    need(text.startswith(head) and re.fullmatch(
        r"wall [0-9]+\.[0-9]{3} cpu [0-9]+\.[0-9]{2}\nCHECK FAILED\n", text[len(head):]),
        ("incomplete five-site traversal", text[-400:]))


def check(out, jobs, complete):
    baseline = reference(out, complete)
    _, _, offsets, under = four.reference()
    rows, tasks, parts = five.inventory()
    binary = out / "bin"
    env = {key: value for key, value in os.environ.items()
           if key != "XCOVER_DUMP" and not key.startswith("DYLD_")}

    def root(i):
        # Rejection occurs before either the trace or the index is published.
        uf = 8 * (under[i + 1] - under[i])
        for name, bit in FLAGS.items():
            with TemporaryDirectory() as tmp:
                expected = f"root {i} guard 0 flags {bit | uf}\nreject floating guard\n"
                text = execute([binary / "guard4", tmp, i, i + 1], rc=2,
                               env=dict(env, D4_TEST_FENV=name), error=lambda s: s == expected)
                need(not text and all((Path(tmp) / f).stat().st_size == 0
                                     for f in ("trace.bin", "index.txt")), ("published root", i))
        return f"root {i} underflow {uf // 8}"

    def unit(row):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            pos = row["task_start"]
            (d / "tasks.txt").write_bytes(tasks[pos:pos + row["task_bytes"]])
            (d / "records.txt").write_bytes(five.unpack(row, parts))
            for name, bit in FLAGS.items():
                expected = f"REJECT worker 0 flags {bit} scale 0\n"
                text = execute([binary / "xcover", "check", "tasks.txt", d, 1], cwd=d, rc=1,
                               env=dict(env, D4_TEST_FENV=name), error=lambda s: s == expected)
                check_counts(text, row["counts"])
        return f"unit {row['id']} records {row['counts']['records']}"

    roots = sorted(range(4096), key=lambda i: offsets[i] - offsets[i + 1])
    rows.sort(key=lambda r: -r["walksize"])
    if not complete:
        roots = [2, 84]
        rows = [next(r for r in rows if r["id"] == "h24531-10100011")]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for test, items in ((root, roots), (unit, rows)):
            pending = {pool.submit(test, x): x if test is root else x["id"] for x in items}
            try:
                for future in as_completed(pending):
                    try:
                        label = future.result()
                    except Exception as exc:
                        raise RuntimeError(f"{test.__name__} {pending[future]} failed") from exc
                    print("REJECTED", *FLAGS, label, flush=True)
            except BaseException:
                for f in pending:
                    f.cancel()
                raise
    need(reference(out, complete) == baseline, "changed replay")
    print(f"PASS_FLAGS roots={len(roots)} units={len(rows)} "
          f"rejections={len(FLAGS) * (len(roots) + len(rows))}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("output", type=Path, help="successful output from data/verify/check.py")
    parser.add_argument("--jobs", choices=("1", "2", "3", "4"), default="1")
    parser.add_argument("--all", action="store_true", help="exercise all roots and units")
    args = parser.parse_args()
    # A supervising process can stop the whole process group. Let the pool
    # cancel queued work and wait for the running subprocesses to be reaped.
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    check(args.output.resolve(), int(args.jobs), args.all)
