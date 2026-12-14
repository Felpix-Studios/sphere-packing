"""Expand the exact angular tables in an isolated workspace and repeat the four checks."""
from compression import zstd
import os
from pathlib import Path
import re
import shutil
import tarfile
import tempfile
from common import DATA, PYTHON, VERIFY, execute, natural, need, read, sha, write

STAGES = {"geometry": 6, "kissing": 1, "low": 8, "joint": 2}
ARCHIVES = {"kissing-0": 89, "kissing-1": 242, "frames": 491, "lower-orders": 2}


def unpack(base):
    index = read(DATA/"archive.json")
    need(len(index) == sum(ARCHIVES.values()), "wrong table census")
    total = 0
    for key, expected in ARCHIVES.items():
        count = 0
        with zstd.open(DATA/(key+".tar.zst"), "rb") as stream:
            with tarfile.open(fileobj=stream, mode="r|") as pack:
                for item in pack:
                    row = index.pop(item.name, None)
                    target = base/item.name
                    need(row is not None and len(row) == 3 and row[0] == key and natural(row[1])
                         and row[1] == item.size and 0 < item.size <= 32<<20 and item.isreg()
                         and target.resolve() == target and base in target.parents
                         and not Path(item.name).is_absolute(), ("bad archive member", item.name))
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("xb") as dest, pack.extractfile(item) as src:
                        shutil.copyfileobj(src, dest, 1 << 20)
                    need(target.stat().st_size == row[1] and sha(target) == row[2], item.name)
                    count += 1
                    total += item.size
        need(count == expected, "incomplete table " + key)
    need(not index, "unpacked subset only")
    print("PASS_TABLES", sum(ARCHIVES.values()), "members", total, "bytes", flush=True)


def run(out, full):
    results = {}
    with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
        root = Path(tmp)
        base = root/"d4-optimality-proof"
        shutil.copytree(VERIFY/"star", base)
        shutil.copytree(DATA/"star", base, dirs_exist_ok=True)
        unpack(base)
        w = base/"sharp-count"
        # These are raw certificate inputs; no binary or previous job result is installed.
        needed = (w/"step2/proof/inputs.sha256").read_text().splitlines()
        seen = set()
        for line in needed:
            h, name = line.split()
            p = w/"jobs"/name
            need(p.resolve() == p and w/"jobs" in p.parents and p not in seen and sha(p) == h, name)
            seen.add(p)
        need(len(seen) == 15, "three local certificates")
        if not full:
            execute([*PYTHON, "-I", base/"assembly/short.py"], cwd=root, verbose=True,
                    tail="PASS SHORT mass=24 D=0.003,0.08,0.16 sigma<0.00084 h>0.027 controls=7")
            execute([*PYTHON, "-I", w/"team/ashell/cap.py"], cwd=root, verbose=True,
                    tail="PASS STURM CAP AND EVEN FACTORS")
            return results
        for stage, count in STAGES.items():
            print("START", stage, flush=True)
            job = w/"jobs"/("repeat-"+stage)
            (job/"tmp").mkdir(parents=True)
            cmd = [*PYTHON, "-I", base/"assembly/final/local.py", stage, job]
            text = execute(cmd, cwd=root, env=dict(os.environ, TMPDIR=str(job/"tmp")))
            (out/(stage+".txt")).write_text(text)
            lines = text.splitlines()
            receipt = job/"local.json"
            footer = f"PASS_LOCAL_REPEAT {stage} {count} {sha(receipt)}"
            need(text.endswith(footer+"\n") and lines.count(footer) == 1 and
                 lines.count("PASS_LOCAL_CONTROLS 6") == 1, ("star result", stage))
            meta = read(receipt)
            need(len(meta["events"]) == count and meta["mode"] == stage
                 and meta["source"] == sha(base/"assembly/final/local.py"), "checker output")
            evidence = out/stage
            evidence.mkdir()
            for i, h in enumerate(meta["events"], 1):
                p = job/f"event-{i:02d}.json"
                event = read(p)
                need(sha(p) == h and natural(event["exit"]) and event["exit"] == 0, "event mismatch")
                shutil.copyfile(p, evidence/p.name)
            shutil.copyfile(receipt, evidence/receipt.name)
            results[stage] = sha(receipt)
            print(footer, flush=True)
    return results
