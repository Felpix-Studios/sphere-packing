#!/bin/sh
# Build tests/frontier_api_test.cpp against bin/libd4graph.a and run it; the output must equal the shipped frontier.json.
#   sh tests/run_api_test.sh      (after sh build.sh and sh build.sh lib)
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
COMMON=${COMMON:-$HERE/../common}
. "$HERE/../buildenv.sh"
setup_build
OBJ=$HERE/bin/obj
# shellcheck disable=SC2086
$CXX $CXXFLAGS_BASE -I"$COMMON" -I"$HERE/src" $FLINT_INC $LZMA_INC "$HERE/tests/frontier_api_test.cpp" \
  "$HERE/bin/libd4graph.a" "$OBJ/common_pyfloat.o" "$OBJ/common_rational.o" "$OBJ/common_json.o" "$OBJ/common_util.o" "$OBJ/common_ctx.o" \
  $FLINT_LIBS $LZMA_LIBS $LDFLAGS_BASE -o "$HERE/bin/frontier_api_test"
"$HERE/bin/frontier_api_test" > "$HERE/bin/frontier_api_test.out"
cmp "$HERE/bin/frontier_api_test.out" "$HERE/../../graph/work/completed/2026-11-25-checkpoint8-verification/frontier.json" \
  && echo "frontier_api_test: IDENTICAL to the shipped frontier.json"
rm -f "$HERE/bin/frontier_api_test.out"
