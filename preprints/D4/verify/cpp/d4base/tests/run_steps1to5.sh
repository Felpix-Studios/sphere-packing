#!/bin/sh
# Driver-level run of steps 1 to 5 with the C++ programs, from a fresh copy of the package
# outside the project, with a stripped environment. Runs the same commands, with the same pass
# tests, as steps 01 to 05 of the driver (verify/cpp/driver).
#   sh verify/cpp/d4base/tests/run_steps1to5.sh WORKDIR [--workers W] [--graph-lib LIB]
# WORKDIR must not exist. It receives pkg/ (the copy), out/ (step outputs and logs) and the
# SHA-256 lists of the copy before and after the run. Without --graph-lib the census library is
# built in the copy with `graph/build.sh lib`. Exit 0 only if all five steps pass and the copy is unchanged.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
SRC=$(cd "$HERE/../../.." && pwd)
. "$HERE/../buildenv.sh"
WORK=${1:?usage: run_steps1to5.sh WORKDIR [--workers W] [--graph-lib LIB]}
shift
WORKERS=2
GLIB=""
while [ $# -gt 0 ]; do
  case $1 in
    --workers) WORKERS=$2; shift 2 ;;
    --graph-lib) GLIB=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
[ ! -e "$WORK" ] || { echo "$WORK exists" >&2; exit 2; }
mkdir -p "$WORK"
PKG=$WORK/pkg
OUT=$WORK/out
mkdir -p "$PKG" "$OUT/logs"
# fresh copy: sources only, no build products
copy_package "$SRC" "$PKG" || exit 2
ENV="env -i HOME=$WORK PATH=${SAFE_PATH:-/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin:/usr/local/bin} CXX=${CXX:-c++} FLINT_PREFIX=${FLINT_PREFIX:-}"
B=$PKG/verify/cpp/d4base
if [ -z "$GLIB" ]; then
  $ENV sh "$PKG/verify/cpp/graph/build.sh" lib > "$OUT/logs/build_graph_lib.log" 2>&1
  GLIB=$PKG/verify/cpp/graph/bin/libd4graph.a
fi
$ENV GRAPH_LIB="$GLIB" sh "$B/build.sh" verify_order_stat verify_typed assemble link_base verify_all test_verifier test_controls test_assemble check_d4_target current_d4 > "$OUT/logs/build.log" 2>&1
tail -1 "$OUT/logs/build.log"
hash_tree() { sha256_tree "$PKG" "$1"; }
hash_tree "$WORK/before.sha256"
cd "$PKG"
pass=0
fail=0
status() { # status NAME RESULT
  echo "$2  $1"
  if [ "$2" = PASS ]; then pass=$((pass + 1)); else fail=$((fail + 1)); fi
}
run() { # run NAME CMD...   (log in OUT/logs/NAME.log, stdout in OUT/NAME.stdout, exit code in OUT/NAME.exit)
  name=$1; shift
  set +e
  nice -n 10 $ENV "$@" > "$OUT/$name.stdout" 2> "$OUT/$name.stderr"
  echo $? > "$OUT/$name.exit"
  set -e
}
has() { grep -qF -- "$2" "$OUT/$1.stdout" && [ "$(cat "$OUT/$1.exit")" = 0 ]; }
run s01 "$B/bin/verify_all" --out "$OUT/base" --workers "$WORKERS"
if has s01 'D4 VERIFICATION: PASS'; then status "01 base certificates" PASS; else status "01 base certificates" FAIL; fi
run s02 "$B/bin/verify_order_stat" data/radial_blend/CC27_D16_r5_blend30.json "$OUT/blend.verified.json"
if has s02 'PASS: kernel and 3 radial bounds hold'; then status "02 sixth radial kernel" PASS; else status "02 sixth radial kernel" FAIL; fi
run s03 "$B/bin/link_base" "$OUT/base" "$OUT/blend.verified.json"
if has s03 'D4_BASE_LINK_PASS'; then status "03 link base to branch table" PASS; else status "03 link base to branch table" FAIL; fi
run s04 "$B/bin/check_d4_target"
if has s04 '"strict_ceiling": "0.628071145232134"'; then status "04 final assembly" PASS; else status "04 final assembly" FAIL; fi
run s05 "$B/bin/current_d4"
if [ "$(cat "$OUT/s05.exit")" = 0 ] && cmp -s "$OUT/s05.stdout" data/v36-endpoint.json; then status "05 second final assembly" PASS; else status "05 second final assembly" FAIL; fi
hash_tree "$WORK/after.sha256"
if cmp -s "$WORK/before.sha256" "$WORK/after.sha256"; then echo "PASS  package copy unchanged by the run ($(wc -l < "$WORK/after.sha256" | tr -d ' ') files)"; else echo "FAIL  package copy changed"; fail=$((fail + 1)); fi
echo "steps passed: $pass, failed: $fail"
[ "$fail" = 0 ]
