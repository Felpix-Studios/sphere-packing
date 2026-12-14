"""Entry point for the stand-alone D4 certificate checks. See README.md."""
import argparse
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

from common import DATA, PYTHON, ROOT, VERIFY, need, read, sha, write

MODES = {"full": 8, "cells": 4, "stars": 4, "quick": 1, "data": 0}
GIB = 1 << 30


def usage(path):
    total = 0
    for folder, _, files in os.walk(path):
        for name in files:
            try:
                total += os.stat(os.path.join(folder, name), follow_symlinks=False).st_size
            except FileNotFoundError:
                pass  # A transient input or traversal has just been released.
    return total


def shutdown(p):
    # This is our unreaped child and session leader, never a PID from a status file.
    if p.poll() is None:
        try:
            os.killpg(p.pid, signal.SIGTERM)
            p.wait(timeout=4)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    return p.wait()


def supervise(out, cmd, env, mode, *, budget=GIB, floor=2*GIB, ram=2*GIB, interval=2):
    import psutil
    clock = time.monotonic()
    state = dict(state="running", pid=os.getpid(), started=time.time(), command=list(map(str,cmd)),
                 peak_bytes=0, peak_rss=0, budget=budget, floor=floor, ram=ram, reason=None, child_exit=None)
    flags = []
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, lambda s, frame: flags.append(s))

    def sample():
        used = usage(out)
        free = shutil.disk_usage(out).free
        rss = 0
        for proc in [parent, *parent.children(recursive=True)]:
            try:
                rss += proc.memory_info().rss
            except psutil.NoSuchProcess:
                pass
        state.update(peak_bytes=max(state["peak_bytes"], used), peak_rss=max(state["peak_rss"], rss),
                     elapsed=time.monotonic()-clock, bytes=used, free=free, rss=rss)
        if flags or (out/"STOP").exists():
            raise RuntimeError("stop requested")
        if free < floor+(128<<20) or used > budget-(64<<20):
            raise RuntimeError("storage guard")
        if rss > ram:
            raise RuntimeError("memory guard")

    p = None
    footer = ""
    try:
        parent = psutil.Process()
        sample()
        write(out/"status.json", state)
        with (out/"run.log").open("xb") as log:
            p = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, cwd=ROOT, env=env,
                                 stdin=subprocess.DEVNULL, start_new_session=True)
            state.update(worker=p.pid, worker_start=psutil.Process(p.pid).create_time())
            while p.poll() is None:
                sample()
                write(out/"status.json", state)
                try:
                    p.wait(timeout=interval)
                except subprocess.TimeoutExpired:
                    pass
            state["child_exit"] = p.wait()
        sample()
        need(state["child_exit"] == 0, "worker failed, see run.log")
        result = out/"result.json"
        info = read(result)
        groups = MODES[mode]
        end = f"FINISHED {mode} {groups} {sha(result)}"
        raw = (out/"run.log").read_text()
        need(raw.endswith(end+"\n") and raw.splitlines().count(end) == 1 and info["mode"] == mode
             and len(info["groups"]) == groups and info["manifest"] == sha(ROOT/"SHA256SUMS"),
             "incomplete result")
        label = "PASS_D4_" if info.get("reference", True) else "DIFFERENT_BUILD_D4_"
        footer = label + mode.upper() + f" groups={groups} manifest={info['manifest']}"
        state.update(state="passed" if info.get("reference", True) else "different-build",
                     result=sha(result), finished=time.time(), footer=footer)
    except BaseException as error:
        if p is not None:
            state["child_exit"] = shutdown(p)
        state.update(state="failed", reason=str(error), finished=time.time())
        print("FAILED", state["reason"], "child status", state["child_exit"], file=sys.stderr, flush=True)
    try:
        write(out/"status.json", state)
    except OSError as error:
        (out/"status.json").unlink(missing_ok=True)
        print("FAILED saving terminal status", error, "child status", state["child_exit"], file=sys.stderr)
        return 1
    if state["state"] == "failed":
        return 1
    print(footer, flush=True)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--out", required=True, type=Path, help="a new directory for this run")
    parser.add_argument("--mode", choices=MODES, default="full", help="default: full")
    parser.add_argument("--jobs", choices=tuple("123456"), default="1", help="parallel cell workers")
    parser.add_argument("--allow-different-build", action="store_true",
                        help="diagnostic comparison only if a guarded executable differs")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3,14):
        parser.error("use CPython 3.14 with assertions enabled")
    out = args.out.resolve()
    if out.exists() or any(out.is_relative_to(p) for p in (DATA, VERIFY, ROOT/".git")):
        parser.error("choose a new output directory outside the input trees")
    if args.mode != "data" and not Path("/usr/bin/clang++").is_file():
        parser.error("install the reference C++ toolchain or use --mode data")
    if args.mode in ("full","cells","quick") and (platform.system(),platform.machine()) != ("Darwin","arm64"):
        parser.error("the instruction audits require Apple Silicon macOS")
    env = dict(os.environ)
    for var in ("PYTHONPATH","PYTHONHOME","PYTHONOPTIMIZE","XCOVER_DUMP","D4_TEST_FENV","DYLD_INSERT_LIBRARIES",
                "DYLD_LIBRARY_PATH","DYLD_FRAMEWORK_PATH"):
        env.pop(var, None)
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
                "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[var] = "1"
    out.mkdir(parents=True, exist_ok=False)
    (out/"tmp").mkdir()
    env.update(TMPDIR=str(out/"tmp"), PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1")
    cmd = [*PYTHON, "-u", VERIFY/"worker.py", out, args.mode, args.jobs, str(int(not args.allow_different_build))]
    print("Monitoring", out/"run.log", "and", out/"status.json", flush=True)
    return supervise(out, cmd, env, args.mode)


if __name__ == "__main__":
    sys.exit(main())
