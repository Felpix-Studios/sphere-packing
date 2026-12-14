"""Strict file and process interfaces shared by the replay drivers."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

VERIFY = Path(__file__).resolve().parent
ROOT = VERIFY.parent
DATA = ROOT / "data"
PYTHON = [sys.executable, "-B"]
CXX = "/usr/bin/clang++"
# Contraction control alone lets Clang sink arithmetic past fetestexcept.
FPOPTS = ["-fno-fast-math", "-ffp-model=strict", "-ffp-contract=off"]
BASE = [CXX, "-std=c++20", "-O3", *FPOPTS]


def need(ok, context):
    if not ok:
        raise ValueError(str(context))


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    def unique(items):
        result = dict(items)
        need(len(result) == len(items), f"duplicate key in {path}")
        return result

    def invalid(s):
        raise ValueError(f"nonfinite number {s} in {path}")

    return json.loads(path.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)


def natural(value):
    return type(value) is int and 0 <= value < 2**63


def write(path, obj):
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_text(text, encoding="utf-8")
    tmp.replace(path)


def execute(args, *, rc=0, cwd=ROOT, env=None, error=None, tail=None, verbose=False, timeout=3600):
    """Successful children must exit cleanly. Rejections must be intentional."""
    cmd = [str(s) for s in args]
    if verbose:
        print("RUN", *cmd, flush=True)
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=timeout)
    out = p.stdout.decode("utf-8")
    err = p.stderr.decode("utf-8")
    if p.returncode != rc or (error is None and err) or (error is not None and not error(err)):
        raise RuntimeError(f"{cmd!r} exited {p.returncode}, expected {rc}\n{out[-2400:]}\n{err[-2400:]}")
    if tail is not None:
        need(out.endswith(tail + "\n") and out.splitlines().count(tail) == 1, (cmd, tail, out[-800:]))
    if verbose and out:
        print(out, end="", flush=True)
    return out


def verify_files():
    index = ROOT / "SHA256SUMS"
    lines = index.read_text().splitlines()
    present = {str(f.relative_to(ROOT)) for d in (VERIFY, DATA) for f in d.rglob("*")
               if f.is_file() and "__pycache__" not in f.parts and f.name != ".DS_Store"}
    seen = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        p = ROOT / name
        need(name in present and name not in seen and p.resolve() == p, ("bad file list", name))
        need(sha(p) == expected, "digest mismatch: " + name)
        seen.add(name)
    need(seen == present and len(seen) >= 150, "incomplete file list " + repr(present - seen))
    return sha(index)
