"""Recompute the four-site enclosure word and read the closed partition twice."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import math
from pathlib import Path
import re
import tempfile
import time
from common import DATA, digest, execute, need, write

HERE = DATA/"four"
COUNTS = [448758, 275473, 0, 747, 1, 4601964, 796201, 0, 6119048, 424, 796201]


def parse(line, number):
    fields = line.decode("ascii").split(" ")
    need(len(fields) == 16 and all(re.fullmatch(r"0|[1-9][0-9]{0,19}", x)
                                  for i, x in enumerate(fields) if i != 4), "four-site index syntax")
    i, total, signature, under = map(int, fields[:4])
    price = float(fields[4])
    c = list(map(int, fields[5:]))
    need(i == number and 1 <= total < 25000000 and 0 <= signature < 2**64 and under in (0, 1)
         and sum(c[:10]) == total == 1 + 2*c[8] + c[9] and c[7] == 0 and c[6] == c[10]
         and (math.isfinite(price) and price > 0 if c[6] else price == 0), "four-site index counts")
    return total, under, c


def reference():
    lines = (HERE/"index.txt").read_bytes().splitlines(keepends=True)
    trace = (HERE/"trace.bin").read_bytes()
    need(len(lines) == 4096 and all(s.endswith(b"\n") for s in lines), "four-site index length")
    offsets = [0]
    under = [0]
    counts = [0]*11
    for i, line in enumerate(lines):
        n, u, row = parse(line[:-1], i)
        offsets.append(offsets[-1] + n)
        under.append(under[-1] + u)
        counts = [a+b for a,b in zip(counts, row, strict=True)]
    need(under[-1] == 548 and counts == COUNTS and len(trace) == offsets[-1] == 12242616,
         "four-site total")
    first = lines[0][:-1]
    for bad in (b"0.5"+first[1:], lines[1][:-1], b"0", first+b" 0", first.replace(b"67529 ",b"67528 ",1)):
        try:
            parse(bad, 0)
        except ValueError:
            continue
        raise ValueError("accepted malformed index")
    return lines, trace, offsets, under


def readers(out, trace, lines):
    b = out/"bin"
    grid = HERE/"m1_l4_grid.npy"
    def read(folder, fail):
        first = [b/"tree4", folder, "0", "4096"]
        second = [b/"intervals", "four", folder, grid]
        if fail:
            for cmd, prefix in ((first, "reject"), (second, "REJECT ")):
                execute(cmd, rc=2, error=lambda s:s.startswith(prefix))
        else:
            execute(first, tail="L4 COMPLETE TILING 0 4096", verbose=True)
            execute(second, verbose=True,
                    tail="PASS_INTERVALS4 roots=4096 visits=12242616 triangle=16952 otherOut=258521 collapsed=424 maxFixed=6 UFroots=548 massBits=60")
    read(HERE, False)
    with tempfile.TemporaryDirectory(dir=out/"tmp") as temp:
        broken = Path(temp)
        idx = b"".join(lines)
        (broken/"index.txt").write_bytes(idx)
        loc = next(i for i, c in enumerate(trace) if c >= 129)
        for data in (trace[:-1], trace+b"0", b"!"+trace[1:], trace[:loc]+b"\x80"+trace[loc+1:]):
            (broken/"trace.bin").write_bytes(data)
            read(broken, True)
        (broken/"trace.bin").write_bytes(trace)
        for data in (b"0.5"+idx[1:], lines[1]+idx[len(lines[0]):], idx.replace(b"67529 ", b"67528 ",1)):
            (broken/"index.txt").write_bytes(data)
            read(broken, True)
    print("PASS_FOUR_CONTROLS index=5 readers=14", flush=True)


def run(out, workers, full):
    lines, trace, offsets, under = reference()
    path = out/"four"
    path.mkdir()
    def chunk(span):
        start = time.monotonic()
        i, j = span
        count = offsets[j] - offsets[i]
        with tempfile.TemporaryDirectory(dir=out/"tmp") as tmp:
            d = Path(tmp)
            log = execute([out/"bin/guard4", d, i, j])
            raw = (d/"trace.bin").read_bytes()
            idx = (d/"index.txt").read_bytes()
            need(raw == trace[offsets[i]:offsets[j]], ("different four-site decisions", span))
            # Compare all the other fields before the diagnostic bit in column four.
            rows = idx.splitlines(keepends=True)
            need(len(rows) == j-i, ("four-site index length", span))
            changed = []
            for root, row in enumerate(rows, i):
                a, b = row.split(b" "), lines[root].split(b" ")
                need(len(a) == 16 and a[:3]+a[4:] == b[:3]+b[4:], ("different four-site index", root))
                if a[3] != b[3]:
                    changed.append(root)
            need(not changed, ("different underflow diagnostics only", changed))
            uf = under[j]-under[i]
            output = log.splitlines(keepends=True)
            need(output and output[-1] == f"GUARDED {i} {j} {count} {uf}\n" and
                 all(re.fullmatch(r"monitor [0-9]+ [0-9]+ nodes [0-9]+ underflow roots\n", s)
                     for s in output[:-1]), "guarded-four log")
        write(path/f"{i:04d}.json", dict(first=i, end=j, decisions=count, trace=digest(raw),
                                         index=digest(idx), underflow_roots=uf, seconds=time.monotonic()-start))
        return count
    # The short run still exercises a value leaf.
    groups = [(i,i+32) for i in range(0,4096,32)] if full else [(1,2)]
    groups.sort(key=lambda p: offsets[p[0]]-offsets[p[1]])
    count = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(chunk, s) for s in groups]
        try:
            for i, fut in enumerate(as_completed(futures), 1):
                count += fut.result()
                if i == 1 or i%8 == 0 or i == len(groups):
                    print("FOUR", i, "/", len(groups), "groups", count, "decisions", flush=True)
        except BaseException:
            for fut in futures:
                fut.cancel()
            raise
    readers(out, trace, lines)
    if full:
        need(count == len(trace) and len(list(path.glob("*.json"))) == 128, "incomplete four-site run")
        print("PASS_REPEAT_FOUR roots=4096 visits=12242616", flush=True)
    return dict(full=full, groups=len(groups), decisions=count,
                underflow_roots=sum(under[j]-under[i] for i,j in groups))
