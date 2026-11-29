#!/bin/sh
# Driver-level run of step 26 (check_d4_slack --base OUT/base) from a fresh copy of the package outside the project, with a
# stripped environment. Builds in the copy, runs the checker, requires exit 0, empty stderr and a stdout equal to the stdout
# section of the reference log (when REF_LOG is given), and checks that the copy is unchanged by the run (SHA-256 list of every
# file of the copy before and after, build products included).
#   sh verify/cpp/slack/tests/run_slack.sh WORKDIR BASE_OUT [REF_LOG]
# BASE_OUT is the folder OUT/base of step 1 (read only). D4_SLACK_JOBS bounds the number of concurrent stage processes.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
SRC=$(cd "$HERE/../../.." && pwd)
. "$HERE/../buildenv.sh"
WORK=${1:?usage: run_slack.sh WORKDIR BASE_OUT [REF_LOG]}
BASE=${2:?usage: run_slack.sh WORKDIR BASE_OUT [REF_LOG]}
REF=${3:-}
[ ! -e "$WORK" ] || { echo "$WORK exists" >&2; exit 2; }
mkdir -p "$WORK/out"
PKG=$WORK/pkg
copy_package "$SRC" "$PKG" || exit 2
ENV="env -i HOME=$WORK PATH=${SAFE_PATH:-/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin:/usr/local/bin} CXX=${CXX:-c++} FLINT_PREFIX=${FLINT_PREFIX:-} D4_SLACK_JOBS=${D4_SLACK_JOBS:-4} TMPDIR=$WORK/tmp"
mkdir -p "$WORK/tmp"
$ENV sh "$PKG/verify/cpp/slack/build.sh" check_d4_slack > "$WORK/out/build.log" 2>&1
tail -1 "$WORK/out/build.log"
hash_tree() { sha256_tree "$PKG" "$1"; }
hash_tree "$WORK/before.sha256"
fail=0
set +e
nice -n 10 $ENV "$PKG/verify/cpp/slack/bin/check_d4_slack" --base "$BASE" > "$WORK/out/stdout.txt" 2> "$WORK/out/stderr.txt"
code=$?
set -e
if [ $code = 0 ] && grep -q '"status": "D4_SLACK_FLOORS_PASS"' "$WORK/out/stdout.txt" && [ ! -s "$WORK/out/stderr.txt" ]; then
  echo "PASS  check_d4_slack --base (exit 0, D4_SLACK_FLOORS_PASS, empty stderr)"
else
  echo "FAIL  check_d4_slack --base (exit $code)"; fail=1
fi
if [ -n "$REF" ]; then
  awk '/^--- stdout$/{p=1;next} /^--- stderr$/{p=0} p' "$REF" > "$WORK/out/ref_stdout.txt"
  if cmp -s "$WORK/out/ref_stdout.txt" "$WORK/out/stdout.txt"; then echo "PASS  stdout equals the stdout section of the reference log"; else echo "FAIL  stdout differs from the reference log"; fail=1; fi
fi
hash_tree "$WORK/after.sha256"
if cmp -s "$WORK/before.sha256" "$WORK/after.sha256"; then echo "PASS  package copy unchanged by the run ($(wc -l < "$WORK/after.sha256" | tr -d ' ') files)"; else echo "FAIL  package copy changed"; fail=1; fi
[ "$fail" = 0 ]
