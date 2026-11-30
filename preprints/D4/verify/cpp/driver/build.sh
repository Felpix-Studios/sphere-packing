#!/bin/sh
# Build the C++ driver of the D4 package check into verify/cpp/driver/bin/d4_run_all.
#   sh verify/cpp/driver/build.sh
# Needs a C++17 compiler and FLINT 3 with GMP and MPFR (Homebrew: brew install flint).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
COMMON=${COMMON:-$HERE/../common}
. "$HERE/../buildenv.sh"
setup_build
CXXFLAGS="$CXXFLAGS_BASE -I$COMMON -I$HERE/src -I$HERE/../graph/src $FLINT_INC"
LDFLAGS="$FLINT_LIBS $LDFLAGS_BASE"
BIN=$HERE/bin
OBJ=$BIN/obj
mkdir -p "$OBJ"
for name in pyfloat rational json util ctx; do
  o=$OBJ/common_$name.o
  if [ ! -f "$o" ] || [ -n "$(find "$COMMON" -newer "$o" \( -name '*.cpp' -o -name '*.hpp' \) -print -quit)" ]; then
    $CXX $CXXFLAGS -c "$COMMON/$name.cpp" -o "$o"
  fi
done
# shellcheck disable=SC2086
$CXX $CXXFLAGS "$HERE/src/run_all.cpp" "$OBJ/common_pyfloat.o" "$OBJ/common_rational.o" "$OBJ/common_json.o" "$OBJ/common_util.o" "$OBJ/common_ctx.o" $LDFLAGS -o "$BIN/d4_run_all"
echo "BUILD OK: $BIN/d4_run_all"
$CXX $CXXFLAGS "$HERE/src/flag_exterior.cpp" "$OBJ/common_pyfloat.o" "$OBJ/common_rational.o" "$OBJ/common_ctx.o" $LDFLAGS -o "$BIN/check_flag_exterior"
