"""Check each five-site predicate and independently reconstruct the same closed box tree."""
from collections import Counter
from compression import zstd
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from pathlib import Path
import hashlib
import os
import re
import struct
import tempfile
import threading
import time
from common import DATA, PYTHON, VERIFY, digest, execute, natural, need, read, sha, write

HERE = DATA/"five"
KINDS = "012456XSP"
COMMON = ["tasks", "records", *KINDS, "implicit", "calls", "marked", "gaps"]
FIELDS = [*COMMON, "lanes", "depth"]
CENSUS = "CENSUS PASSED grid 1048576 sym 739263 out 267354 roots 41959 tasks 42952"
EXPECTED = dict(zip(FIELDS, [42952, 16888790, 2058966, 106168, 11360370, 13425, 75594, 2300355,
                           0, 570627, 403285, 15704584, 1616988, 5079396, 1153730, 6467952, 59],
                    strict=True))


def validate_counts(c):
    need(type(c) is dict and set(c) == set(FIELDS) and all(natural(v) for v in c.values()),
         "nonintegral or incomplete counter")
    need(c["tasks"] > 0 and c["records"] == sum(c[k] for k in KINDS)
         and c["records"] == c["tasks"] + c["implicit"] + 2*c["S"]
         and c["X"] == 0 and c["depth"] <= 90 and c["marked"] <= c["lanes"]
         and c["calls"] <= c["lanes"] <= 4*c["calls"]
         and (c["P"] == c["gaps"] == 0 or 0 < c["P"] <= c["gaps"]), "invalid tree counts")


def totals(rows):
    s = Counter()
    for c in rows:
        validate_counts(c)
        s.update(c)
    s["depth"] = max(c["depth"] for c in rows)
    return dict(s)


def inventory():
    rows = read(HERE/"index.json")
    need(type(rows) is list and len(rows) == 1084, "unit census")
    tasks = (HERE/"tasks.txt").read_bytes()
    parts = [HERE/f"forest-{i:02}.zst" for i in range(3)]
    ids = set()
    offsets = [0]*len(parts)
    pos = 0
    for item in rows:
        keys = {"id", "counts", "tasks", "records", "walk", "length", "nbytes", "part",
                "offset", "task_start", "task_bytes", "walksize"}
        need(set(item) == keys and all(natural(item[k]) for k in
             keys - {"id","counts","tasks","records","walk"}), "unit fields")
        name = item["id"]
        need(name not in ids and re.fullmatch("[bh][0-9]{5}(-[01]{1,8})?", name), ("unit id", name))
        ids.add(name)
        validate_counts(item["counts"])
        need(all(re.fullmatch("[a-f0-9]{64}", item[k]) for k in ("walk","tasks","records")),
             "digest syntax")
        p = item["part"]
        need(p < len(parts) and offsets[p] == item["offset"] and 0 < item["length"] <= 40 << 20
             and 0 < item["nbytes"] <= 110 << 20 and 0 < item["walksize"] <= 130 << 20,
             ("unit sizes", name))
        offsets[p] += item["length"]
        need(pos == item["task_start"] and 0 < item["task_bytes"] <= 45000, "task offset")
        block = tasks[pos:pos+item["task_bytes"]]
        need(block.endswith(b"\n") and block.count(b"\n") == item["counts"]["tasks"]
             and digest(block) == item["tasks"], ("tasks", name))
        pos += len(block)
    need(len(tasks) == pos == 951108 and offsets == [f.stat().st_size for f in parts],
         "unassigned bytes")
    need(sum(r["nbytes"] for r in rows) == 695252802 and sum(r["walksize"] for r in rows) == 3155341352
         and totals([r["counts"] for r in rows]) == EXPECTED, "five-site census")
    return rows, tasks, parts


def unpack(row, parts):
    with parts[row["part"]].open("rb") as f:
        f.seek(row["offset"])
        frame = f.read(row["length"])
    dec = zstd.ZstdDecompressor()
    data = dec.decompress(frame, row["nbytes"]+1)
    need(len(frame) == row["length"] and dec.eof and not dec.unused_data and len(data) == row["nbytes"]
         and data.endswith(b"\n") and data.count(b"\n") == row["counts"]["records"]
         and digest(data) == row["records"], ("invalid record frame", row["id"]))
    return data


def census(out, tasks):
    # Recover each root identifier from the actual task, never from an old plan.
    grid = HERE/"roots.npy"
    raw = grid.read_bytes()
    ids = {}
    transitive = 0
    for i, row in enumerate(struct.iter_unpack("<20d", raw[128:])):
        need(all(x in (4,5,6,7) and x+1 == y for x,y in zip(row[:10], row[10:], strict=True)), "grid")
        # Census compares 23 with 24, then 24 with 34, independently.
        need(row[17] >= row[8] and row[18] >= row[9], "adjacent comparison")
        transitive += row[17] < row[9]
        key = b" ".join(str(int(x)).encode() for x in row[:10])
        need(key not in ids, "repeated root")
        ids[key] = str(i).encode()
    need(len(ids) == 41959 and transitive == 1806, "root inventory")
    lines = [ids[t.rsplit(b" ",1)[0]] + b" " + t for t in tasks.splitlines(True)]
    table = b"".join(lines)
    path = out/"assignments.txt"
    path.write_bytes(table)
    mass = out/"bin/mass"
    execute([mass,"census",grid,path], tail=CENSUS, verbose=True)
    with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
        bad = Path(tmp)/"bad"
        for data in [lines[0]+table, table[len(lines[0]):], b"0.5 "+table.split(b" ",1)[1],
                     lines[-1]+table[len(lines[0]):], table[:-1]]:
            bad.write_bytes(data)
            execute([mass,"census",grid,bad], rc=2, error=lambda s:s.startswith("MASS FAILED "))
        broken = bytearray(raw)
        broken[128] ^= 1
        bad.write_bytes(broken)
        execute([mass,"census",bad,path], rc=2, error=lambda s:s.startswith("MASS FAILED "))
    print("PASS_CENSUS_CONTROLS malformed=6", flush=True)


def stats(line, kind):
    keys = COMMON if kind == "DECODE" else FIELDS
    rx = kind + " PASSED " + " ".join(k+r" (0|[1-9][0-9]{0,11})" for k in keys) + "\n"
    m = re.fullmatch(rx, line)
    need(m, ("invalid reader result", kind, line[:360]))
    return dict(zip(keys, map(int, m.groups()), strict=True))


def checked(line, c):
    fields = ["records","sym","out","V","U01","F01","TH","G","PS","S","slab calls","failed"]
    rx = " ".join(k+r" (0|[1-9][0-9]{0,11})" for k in fields)
    rx += r" wall [0-9]+\.[0-9]{3} cpu [0-9]+\.[0-9]{2}\n"
    rx += f"CHECK PASSED tasks {c['tasks']}: every branch closed and every recorded predicate reproduced\n"
    m = re.fullmatch(rx, line)
    need(m and list(map(int,m.groups())) == [c["records"], c["0"], c["1"], c["2"], 0, c["4"], c["5"],
        c["6"], c["P"], c["S"], c["calls"], 0], ("predicate count mismatch",line[-400:]))


def controls(out):
    b = out/"bin"
    proof = execute([*PYTHON, "-I", VERIFY/"five/controls.py", b/"decode", b/"xcover"],
                    tail="CONTROLS PASSED {'accepted': 21, 'rejected': 57}")
    (out/"reader-tests.txt").write_text(proof)
    print(proof.splitlines()[-1], flush=True)
    d = HERE/"controls"
    a = (d/"t03/task.txt").read_text()
    r = (d/"t03/records.txt").read_text()
    w = (d/"t03.actual").read_text()
    with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
        t, f, u = [Path(tmp)/k for k in ("tasks", "records", "walk")]
        def attempt(x, y, z, ok):
            for path, s in [(t,x), (f,y), (u,z)]:
                path.write_text(s)
            args = [b/"mass", "unit", t, f, u]
            if ok:
                c = stats(execute(args), "MASS")
                need((c["S"],c["P"],c["marked"],c["gaps"],c["calls"]) == (1,2,18,4,5), "fixture")
            else:
                need((x,y,z) != (a,r,w), "unchanged mutation")
                execute(args, rc=2, error=lambda s:s.startswith("MASS FAILED "))
        attempt(a,r,w,True)
        attempt(a,"".join(reversed(r.splitlines(True))),w,True)
        trial = [(a+a,r,w),(a[:-1],r,w),(a.replace("7 ","7.5 ",1),r,w),
                 (a,r[:-1],w),(a,r+r,w),(a,r.split("\n",1)[1],w),(a,r.replace("0 1 P","0 0 P"),w),
                 (a,r.replace("0 0 P","0 01 P"),w),(a,r.replace("0 0 P","0 00 P"),w),
                 (a,r.replace(" S 7 0"," S 7 1"),w),(a,r.replace(" S 7 0"," S 10 0"),w),
                 (a,r.replace(" S 7 0"," S 7 0.5"),w),(a,r.replace(" 4 14 "," 4 16 ",1),w),
                 (a,r.replace(" 4 14 "," 4 0 ",1),w),(a,r.replace("p+2","p-102",1),w),
                 (a,r.replace("p+2","p+02",1),w),(a,r.replace(" P 7 0"," 3"),w),
                 (a,r,w[:-1]),(a,r,w+w),(a,r,w.replace("8126464","8126465",1)),
                 (a,r,w.replace(" 0 0x0p+0"," 1 0x0p+0",1)),(a,r,w.replace("inf 0","inf 1",1)),
                 (a,r,w.replace("rest 2","rest 3",1)),(a,r,w.replace("fec9","fec8",1))]
        for case in trial:
            attempt(*case,False)
    for case in ({"tasks":0.5}, {"tasks": True}, {"S":-1}, {"depth":91}, {"X":1}, {"records":0}):
        try:
            validate_counts({**EXPECTED, **case})
        except ValueError:
            continue
        raise ValueError("accepted bad count")
    print("PASS_MASS_CONTROLS accepted=2 rejected=24 bad_counts=6", flush=True)


class Scratch:
    """Cap concurrent temporary records and two copies of each expanded traversal."""
    def __init__(self):
        self.used = self.peak = 0
        self.cv = threading.Condition()

    @contextmanager
    def reserve(self, size):
        limit = 575 << 20
        need(0 < size <= limit, "unit scratch exceeds buffer")
        with self.cv:
            self.cv.wait_for(lambda: self.used+size <= limit)
            self.used += size
            self.peak = max(self.peak, self.used)
        try:
            yield
        finally:
            with self.cv:
                self.used -= size
                self.cv.notify_all()


def compare(a, b, row):
    need(a.stat().st_size == b.stat().st_size == row["walksize"], "truncated traversal")
    h = hashlib.sha256()
    with a.open("rb") as x, b.open("rb") as y:
        while True:
            block = x.read(1 << 20)
            need(block == y.read(1 << 20), "disagreement on a box or interval")
            if not block:
                break
            h.update(block)
    need(h.hexdigest() == row["walk"], "different traversal from the reviewed one")


def run(out, workers, full):
    rows, tasks, parts = inventory()
    census(out, tasks)
    controls(out)
    path = out/"five"
    path.mkdir()
    b = out/"bin"
    scratch = Scratch()
    def unit(row):
        start = time.monotonic()
        name, c = row["id"], row["counts"]
        with scratch.reserve(row["nbytes"]+2*row["walksize"]), tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
            d = Path(tmp)
            t, f, actual, other = (d/k for k in ("tasks.txt", "records.txt", "actual", "other"))
            pos = row["task_start"]
            t.write_bytes(tasks[pos:pos+row["task_bytes"]])
            f.write_bytes(unpack(row, parts))
            # The guarded binary evaluates every recorded numerical decision.
            env = dict(os.environ, XCOVER_DUMP=str(actual))
            log = execute([b/"xcover","check","tasks.txt",d,1], cwd=d, env=env)
            checked(log, c)
            # One independent reader produces the full traversal for byte comparison.
            first = stats(execute([b/"decode",t,f,other]), "DECODE")
            need(first == {k:c[k] for k in COMMON}, ("first reader", name))
            compare(actual, other, row)
            # The second reconstructs intervals and checks the actual traversal in place.
            text = execute([b/"mass","unit",t,f,actual]).splitlines(keepends=True)
            for line in text[:-1]:
                need(re.fullmatch(r"CAND [12456] (pivot|depth) [0-9]+ [0-9]+ (?:-|[01]{1,90})(?: [0-9]{4}){20}\n",
                                  line), "unexpected reader output")
            result = stats(text[-1], "MASS")
            need(result == c and sha(t) == row["tasks"] and sha(f) == row["records"] and
                 sha(actual) == row["walk"], ("second reader", name))
        write(path/(name+".json"), dict(id=name, counts=result, log=log, tasks=row["tasks"],
              records=row["records"], walk=row["walk"], bytes=row["walksize"], seconds=time.monotonic()-start))
        return result
    order = sorted(rows, key=lambda r:-r["walksize"]) if full else [next(r for r in rows if r["id"]=="h24531-10100011")]
    answers = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(unit,r):r["id"] for r in order}
        try:
            for i, future in enumerate(as_completed(futures),1):
                answers.append(future.result())
                if i == 1 or i%25 == 0 or i == len(order):
                    print("FIVE", i, "/", len(order), "units", sum(a["records"] for a in answers),
                          "records", flush=True)
        except BaseException as e:
            for f in futures:
                f.cancel()
            raise RuntimeError(f"unit failed: {futures[future]}") from e
    total = totals(answers)
    size = sum(r["walksize"] for r in order)
    need(scratch.used == 0 and {p.stem for p in path.glob("*.json")} == {r["id"] for r in order}, "lost unit")
    if full:
        need(total == EXPECTED and len(answers) == 1084 and size == 3155341352, "partial forest")
        print("PASS_REPEAT_FIVE roots=41959 tasks=42952 records=16888790", flush=True)
        print("PASS_DECODE readers=2 units=1084 walk_bytes=3155341352", flush=True)
    return dict(full=full, units=len(answers), decoded=total, walk_bytes=size, scratch=scratch.peak)
