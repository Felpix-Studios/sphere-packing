#!/bin/sh
# Driver-level run of the C++ D4 package check from a fresh copy of the package, outside the project, with a stripped
# environment. The copy holds sources only (no build products); it is built in place with verify/cpp/build.sh.
#   DRAT_TRIM=/path/to/drat-trim sh verify/cpp/driver/tests/fresh_run.sh WORKDIR [--jobs N] [--workers W] [--quick] [--second-checker]
# WORKDIR must not exist. It receives pkg/ (the copy), out/ (the driver output folder, with logs/ and summary.json), build.log and the
# SHA-256 lists of the copy before and after the run. Exit 0 only when the driver exits 0 and the two lists are equal.
# Environment: DRAT_TRIM (required). CXX, FLINT_PREFIX, CPPFLAGS and LDFLAGS_EXTRA reach the build (see buildenv.sh). SAFE_PATH
# replaces the PATH of the stripped environment; it must reach cadical, the C++ compiler and the build tools.
set -u
HERE=$(cd "$(dirname "$0")/.." && pwd)
SRC=$(cd "$HERE/../../.." && pwd)
. "$HERE/../buildenv.sh"
W=${1:?usage: fresh_run.sh WORKDIR [--jobs N] [--workers W] [--quick] [--second-checker]}
shift
[ ! -e "$W" ] || { echo "$W exists" >&2; exit 2; }
: "${DRAT_TRIM:?set DRAT_TRIM to the drat-trim binary}"
mkdir -p "$W/home" || exit 2
copy_package "$SRC" "$W/pkg" || exit 2
ENV="env -i HOME=$W/home PATH=${SAFE_PATH:-/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin:/usr/local/bin} DRAT_TRIM=$DRAT_TRIM CXX=${CXX:-c++} FLINT_PREFIX=${FLINT_PREFIX:-} CPPFLAGS=${CPPFLAGS:-} LDFLAGS_EXTRA=${LDFLAGS_EXTRA:-}"
cd "$W/pkg" || exit 2
$ENV sh verify/cpp/build.sh > "$W/build.log" 2>&1 || { echo "BUILD FAILED"; tail -20 "$W/build.log"; exit 1; }
tail -2 "$W/build.log"
sha256_tree "$W/pkg" "$W/before.sha"
cd "$W" || exit 2
nice -n 10 $ENV "$W/pkg/verify/cpp/driver/bin/d4_run_all" --out "$W/out" "$@" > "$W/driver.log" 2>&1
rc=$?
cat "$W/driver.log"
sha256_tree "$W/pkg" "$W/after.sha"
if cmp -s "$W/before.sha" "$W/after.sha"; then
  echo "PASS  package copy unchanged by the run ($(wc -l < "$W/before.sha" | tr -d ' ') files)"
else
  echo "FAIL  package copy changed during the run"
  diff "$W/before.sha" "$W/after.sha" | head
  rc=1
fi
echo "fresh run exit=$rc"
exit $rc
