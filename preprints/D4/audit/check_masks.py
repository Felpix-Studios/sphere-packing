"""December 14 regression for the mask convention in section 11.3.

Use a fresh quick or full build. Only the temporary copy of the first
determinant call in the three-record fixture changes.
"""
import argparse
from itertools import permutations
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "data/verify"))
from common import DATA, execute, need, read, sha, verify_files


def check(out):
    status = read(out / "status.json")
    result = read(out / "result.json")
    need(status["state"] == "passed" and type(status["child_exit"]) is int and
         status["child_exit"] == 0 and status["result"] == sha(out / "result.json"),
         "incomplete replay")
    need(result["mode"] in ("quick", "cells", "full") and result["manifest"] == verify_files()
         and result["build"] == sha(out / "build.json"), "build or input mismatch")
    images = read(out / "build.json")["images"]
    b = out / "bin"
    for name in ("decode", "mass", "xcover"):
        need(sha(b / name) == images[name], "changed binary " + name)

    fixture = DATA / "five/controls/t03"
    task = fixture / "task.txt"
    walk = fixture.with_suffix(".actual")
    head, *children = (fixture / "records.txt").read_text().splitlines()
    words = head.split()
    need(words[:8] == "0 - S 7 0 4 4 14".split() and children[-1] == "0 0 P 7 0",
         "expected a four-interval call with an inherited-only child")
    pairs = [words[i:i+2] for i in range(8, 16, 2)]

    def attempt(order, mask, valid):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            records = d / "records.txt"
            moved = [x for i in order for x in pairs[i]]
            first = " ".join([*words[:7], str(mask), *moved, *words[16:]])
            records.write_text("\n".join([first, *children, ""]))
            decode = [b / "decode", task, records, d / "decoded"]
            mass = [b / "mass", "unit", task, records, walk]
            numeric = [b / "xcover", "check", task, d, 1]
            env = dict(os.environ, XCOVER_DUMP=str(d / "actual"))
            env.pop("D4_TEST_FENV", None)
            if valid:
                counts = " tasks 1 records 3 0 0 1 0 2 0 4 0 5 0 6 0 X 0 S 1 P 2 implicit 0 calls 5 marked 18 gaps 4"
                execute(decode, tail="DECODE PASSED" + counts)
                execute(mass, tail="MASS PASSED" + counts + " lanes 20 depth 31")
                execute(numeric, env=env, tail="CHECK PASSED tasks 1: every branch closed and every recorded predicate reproduced")
                need((d / "actual").read_bytes() == (d / "decoded").read_bytes() == walk.read_bytes(),
                     ("different traversal", order))
            else:
                execute(decode, rc=1, error=lambda s: s.startswith("DECODE FAILED: task 0 at 0: P not covered"))
                execute(mass, rc=2, error=lambda s: s == "MASS FAILED gap mismatch\n")
                execute(numeric, rc=1, env=env, tail="CHECK FAILED")

    accepted = rejected = 0
    for order in permutations(range(4)):
        # Mask 14 selects original positions 1, 2 and 3.
        mask = sum(1 << j for j, i in enumerate(order) if i != 0)
        attempt(order, mask, True)
        accepted += 1
        if mask != 14:
            attempt(order, 14, False)
            rejected += 1
    need((accepted, rejected) == (24, 18), "incomplete permutation test")
    print("PASS_MASKS preserved=24 changed=18 readers=2 numerical=1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory from verify/check.py")
    check(parser.parse_args().output.resolve())
