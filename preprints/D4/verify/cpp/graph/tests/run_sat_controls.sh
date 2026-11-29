#!/bin/sh
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
COMMON=${COMMON:-$HERE/../common}
. "$HERE/../buildenv.sh"
setup_build
sh "$HERE/build.sh" lib
$CXX $CXXFLAGS_BASE -I"$COMMON" -I"$HERE/src" $FLINT_INC $LZMA_INC "$HERE/tests/sat_controls.cpp" \
    "$HERE/bin/libd4graph.a" "$HERE"/bin/obj/common_*.o $FLINT_LIBS $LZMA_LIBS $LDFLAGS_BASE -o "$HERE/bin/sat_controls"
"$HERE/bin/sat_controls"
