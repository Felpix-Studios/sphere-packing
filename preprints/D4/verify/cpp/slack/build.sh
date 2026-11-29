#!/bin/sh
# Build the step 26 (slack floors) checker into verify/cpp/slack/bin.
#   sh verify/cpp/slack/build.sh [target ...]
# Needs a C++17 compiler and FLINT 3 with GMP and MPFR (Homebrew: brew install flint).
# Flags: strict IEEE binary64 (no fast-math, no FMA contraction), warnings as errors.
# The truncated-cell units (exact, bern, order_stat, typed, assemble) come from ../d4base/src and the
# shared layer from ../common; both are compiled here into bin/obj.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
COMMON=${COMMON:-$HERE/../common}
D4B=$HERE/../d4base/src
. "$HERE/../buildenv.sh"
setup_build
CXXFLAGS="$CXXFLAGS_BASE -I$COMMON -I$D4B -I$HERE/src $FLINT_INC"
LDFLAGS="$FLINT_LIBS $LDFLAGS_BASE"
BIN=$HERE/bin
OBJ=$BIN/obj
mkdir -p "$OBJ"
compile() {
  src=$1; o=$OBJ/$2.o
  if [ ! -f "$o" ] || [ -n "$(find "$src" "$HERE/src" "$D4B" "$COMMON" -newer "$o" \( -name '*.cpp' -o -name '*.hpp' \) -print -quit 2>/dev/null)" ]; then
    $CXX $CXXFLAGS -c "$src" -o "$o"
  fi
}
LIBOBJ=""
for name in pyfloat rational json util ctx; do compile "$COMMON/$name.cpp" "common_$name"; LIBOBJ="$LIBOBJ $OBJ/common_$name.o"; done
for name in pynum geom exact bern d4common d4main order_stat typed assemble; do compile "$D4B/$name.cpp" "d4b_$name"; LIBOBJ="$LIBOBJ $OBJ/d4b_$name.o"; done
SRCS=$(cd "$HERE/src" && ls *.cpp | sed 's/\.cpp$//' | grep -v '^main$')
for name in $SRCS; do compile "$HERE/src/$name.cpp" "$name"; LIBOBJ="$LIBOBJ $OBJ/$name.o"; done
build() {
  out=$1; src=$2
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS "$src" $LIBOBJ $LDFLAGS -o "$BIN/$out"
}
TARGETS=${*:-check_d4_slack}
for t in $TARGETS; do
  case $t in
    check_d4_slack) build check_d4_slack "$HERE/src/main.cpp" ;;
    core_test) build core_test "$HERE/tests/core_test.cpp" ;;
    sign_test) build sign_test "$HERE/tests/sign_test.cpp" ;;
    stage_unit_test) build stage_unit_test "$HERE/tests/stage_unit_test.cpp" ;;
    price_base_test) build price_base_test "$HERE/tests/price_base_test.cpp" ;;
    rank_joint_test) build rank_joint_test "$HERE/tests/rank_joint_test.cpp" ;;
    profiles_test) build profiles_test "$HERE/tests/profiles_test.cpp" ;;
    cubic_test) build cubic_test "$HERE/tests/cubic_test.cpp" ;;
    chain_unit_test) build chain_unit_test "$HERE/tests/chain_unit_test.cpp" ;;
    chain_test) build chain_test "$HERE/tests/chain_test.cpp" ;;
    core_orbits_test) build core_orbits_test "$HERE/tests/core_orbits_test.cpp" ;;
    *) echo "unknown target $t" >&2; exit 2 ;;
  esac
done
echo "BUILD OK: $BIN"
