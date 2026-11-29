#!/bin/sh
# Build the C++ D7 checker and its tests into verify/cpp/bin (own object folder bin/obj_d7).
#   sh verify/cpp/build_d7.sh
# Needs a C++17 compiler (GCC 11 or newer, or clang) and FLINT 3 with GMP and MPFR; see buildenv.sh.
# Flags: strict IEEE binary64 (no fast-math, no FMA contraction).
# It compiles the shared layer (common/) and the D5 checker (D5/d5.cpp) that D7 calls into its own
# object folder; the D5 and common sources are not modified.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/buildenv.sh"
BIN=$HERE/bin
OBJ=$HERE/bin/obj_d7
mkdir -p "$BIN" "$OBJ"
setup_build "$OBJ" build_d7.sh
compile() {  # compile SRC into OBJ/NAME.o
  $CXX $CXXFLAGS -c "$HERE/$1" -o "$OBJ/$2.o"
}
link() {  # link OUT from object files
  out=$1; shift
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS "$@" $LDFLAGS -o "$BIN/$out"
}
# shared layer and the D5 checker
compile common/pyfloat.cpp pyfloat
compile common/rational.cpp rational
compile common/json.cpp json
compile common/util.cpp util
compile common/ctx.cpp ctx
compile common/polylemma.cpp polylemma
COMMON_OBJ="$OBJ/pyfloat.o $OBJ/rational.o $OBJ/json.o $OBJ/util.o $OBJ/ctx.o $OBJ/polylemma.o"
compile D5/d5.cpp d5
compile D5/d5_cert.cpp d5_cert
D5_OBJ="$OBJ/d5.o $OBJ/d5_cert.o"
# the D7 verifier module, and the same module built with NDEBUG (the checker must refuse it)
compile D7/d7.cpp d7
$CXX $CXXFLAGS -DNDEBUG -c "$HERE/D7/d7.cpp" -o "$OBJ/d7_ndebug.o"
D7_OBJ="$OBJ/d7.o"
D7_NDEBUG_OBJ="$OBJ/d7_ndebug.o"
compile D7/verify_d7_main.cpp verify_d7_main
link verify_d7 "$OBJ/verify_d7_main.o" $D7_OBJ $D5_OBJ $COMMON_OBJ
$CXX $CXXFLAGS -DNDEBUG -c "$HERE/D7/verify_d7_main.cpp" -o "$OBJ/verify_d7_main_ndebug.o"
link verify_d7_ndebug "$OBJ/verify_d7_main_ndebug.o" $D7_NDEBUG_OBJ $D5_OBJ $COMMON_OBJ
compile D7/check_d7_global_passage.cpp check_d7_global_passage
link check_d7_global_passage "$OBJ/check_d7_global_passage.o" $COMMON_OBJ
compile D7/endpoint_d7.cpp endpoint_d7
link endpoint_d7 "$OBJ/endpoint_d7.o" $COMMON_OBJ
compile D7/test_controls_d7.cpp test_controls_d7
link test_controls_d7 "$OBJ/test_controls_d7.o" $D7_OBJ $D5_OBJ $COMMON_OBJ
compile D7/test_digest_controls_d7.cpp test_digest_controls_d7
link test_digest_controls_d7 "$OBJ/test_digest_controls_d7.o" $COMMON_OBJ
compile D7/run_d7.cpp run_d7
link run_d7 "$OBJ/run_d7.o" $COMMON_OBJ
compile D7/test_geometry_d7.cpp test_geometry_d7
link test_geometry_d7 "$OBJ/test_geometry_d7.o" $D7_OBJ $D5_OBJ $COMMON_OBJ
compile tests/d7_selftest.cpp d7_selftest
link d7_selftest "$OBJ/d7_selftest.o" $D7_OBJ $D5_OBJ $COMMON_OBJ
compile tests/d7_endpoint_units.cpp d7_endpoint_units
link d7_endpoint_units "$OBJ/d7_endpoint_units.o" $COMMON_OBJ
echo "BUILD OK: $BIN"
echo "compiler: $($CXX --version | head -1)"
echo "flags: $CXXFLAGS"
