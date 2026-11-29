#!/bin/sh
# Run the drivers from a fresh copy of the package, as a reader would. Run from the package folder
# (the one that holds data/ and verify/):
#   sh verify/cpp/tests/fresh_copy_run.sh WORKDIR RUNS [JOBS]
# WORKDIR is a new folder. RUNS is a comma list of d5, d6, d7, d7-fast, d7-quick, for example d5,d6,d7-fast.
# JOBS is the number of worker processes of the D5 and D7 runs (default 2).
#
# The script copies the package to WORKDIR/pkg without verify/cpp/bin, builds in the copy with an empty
# environment (env -i: only HOME in WORKDIR and a short PATH), lists the SHA-256 of every file of the copy,
# runs each driver with the same empty environment into WORKDIR/out-NAME, lists the hashes again, and requires
# that they are equal. It exits 0 only if every run exits 0 and the package did not change.
# Optional variables that it passes on: CXX, FLINT_PREFIX, TMPDIR. PATH_FIRST names a folder that is placed
# first in the PATH of the copy (for example a folder with a python3 that always fails, to show that no
# step calls Python). PATH_EXTRA is appended (for example /opt/homebrew/bin for pkg-config or a compiler).
set -u
W=${1:?usage: fresh_copy_run.sh WORKDIR RUNS [JOBS]}
RUNS=${2:?usage: fresh_copy_run.sh WORKDIR RUNS [JOBS]}
JOBS=${3:-2}
if [ ! -f verify/cpp/build.sh ] || [ ! -f data/D7/D7_BONF_z160c_r2.json ]; then echo "run from the package folder"; exit 2; fi
if [ -e "$W" ]; then echo "refusing: $W exists"; exit 2; fi
SRC=$(pwd)
mkdir -p "$W/home" || exit 2
W=$(cd "$W" && pwd)
cp -R "$SRC" "$W/pkg" || exit 2
rm -rf "$W/pkg/verify/cpp/bin"
PATHV=${PATH_FIRST:+$PATH_FIRST:}/usr/bin:/bin:/usr/sbin:/sbin${PATH_EXTRA:+:$PATH_EXTRA}
# stripped COMMAND...: run COMMAND in the empty environment
stripped() {
  set -- env -i HOME="$W/home" PATH="$PATHV" ${CXX:+CXX="$CXX"} ${FLINT_PREFIX:+FLINT_PREFIX="$FLINT_PREFIX"} ${TMPDIR:+TMPDIR="$TMPDIR"} "$@"
  "$@"
}
sha_of() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi; }
# hashes: the SHA-256 of every file of the copy, one line each. It fails if any file cannot be hashed,
# and the caller compares the number of lines with the number of files.
hashes() {
  (cd "$W/pkg" && find . -type f > "$W/files.tmp" && LC_ALL=C sort "$W/files.tmp" > "$W/files.txt" &&
    while read -r f; do sha_of "$f" || exit 1; done < "$W/files.txt")
}
cd "$W/pkg" || exit 2
pyfiles=$(find . -name '*.py') || exit 1
if [ -n "$pyfiles" ]; then echo "the copy holds a .py file"; exit 1; fi
stripped sh verify/cpp/build.sh > "$W/build.log" 2>&1 || { echo "BUILD FAILED"; tail -20 "$W/build.log"; exit 1; }
tail -3 "$W/build.log" | cut -c1-160
hashes > "$W/before.sha" || { echo "hashing the copy failed"; exit 1; }
[ "$(wc -l < "$W/before.sha")" -eq "$(wc -l < "$W/files.txt")" ] && [ -s "$W/before.sha" ] || { echo "hash list incomplete"; exit 1; }
rc=0
for run in $(echo "$RUNS" | tr ',' ' '); do
  out="$W/out-$run"
  case $run in
    d5) cmd="sh verify/cpp/run_d5_d6.sh 5 $out $JOBS" ;;
    d6) cmd="sh verify/cpp/run_d5_d6.sh 6 $out" ;;
    d7) cmd="verify/cpp/bin/run_d7 $out $JOBS" ;;
    d7-fast) cmd="verify/cpp/bin/run_d7 --fast $out $JOBS" ;;
    d7-quick) cmd="verify/cpp/bin/run_d7 --quick $out" ;;
    *) echo "unknown run $run"; exit 2 ;;
  esac
  echo "run $run: $cmd"
  # shellcheck disable=SC2086
  stripped nice -n 10 $cmd > "$W/driver-$run.log" 2>&1
  r=$?
  tail -n 12 "$out/exit_codes.txt" 2>/dev/null || tail -n 12 "$W/driver-$run.log"
  echo "run $run exit=$r"
  [ "$r" -ne 0 ] && rc=1
done
hashes > "$W/after.sha" || { echo "hashing the copy failed"; rc=1; }
if [ "$(wc -l < "$W/after.sha")" -ne "$(wc -l < "$W/before.sha")" ]; then echo "hash list incomplete after the runs"; rc=1; fi
if cmp -s "$W/before.sha" "$W/after.sha"; then
  echo "package hashes equal before and after ($(wc -l < "$W/before.sha" | tr -d ' ') files)"
else
  echo "PACKAGE CHANGED DURING THE RUNS"; diff "$W/before.sha" "$W/after.sha" | head; rc=1
fi
echo "fresh copy runs exit=$rc"
exit $rc
