#!/bin/sh
# Build the D4 base-step checkers (steps 1 to 5 of verify/run_all.py) into verify/cpp/d4base/bin.
#   sh verify/cpp/d4base/build.sh [target ...]
# Needs a C++17 compiler and FLINT 3 with GMP and MPFR (Homebrew: brew install flint).
# Flags: strict IEEE binary64 (no fast-math, no FMA contraction), warnings as errors.
#
# Steps 4 and 5 (check_d4_target, current_d4) replay the census through the graph part of the
# port (frontier.py). They link GRAPH_LIB, a static library of every graph object except main
# (default: $HERE/../graph/bin/libd4graph.a, made by `sh ../graph/build.sh lib`). The build of
# these two targets fails when the library is missing. The *_shipped targets are test-only: they
# read the shipped frontier.json instead of replaying the census and print a WARNING to stderr.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
COMMON=${COMMON:-$HERE/../common}
. "$HERE/../buildenv.sh"
setup_build
GRAPH_SRC=$HERE/../graph/src
GRAPH_LIB=${GRAPH_LIB:-$HERE/../graph/bin/libd4graph.a}
CXXFLAGS="$CXXFLAGS_BASE -I$COMMON -I$HERE/src $FLINT_INC"
LDFLAGS="$FLINT_LIBS $LDFLAGS_BASE"
BIN=$HERE/bin
OBJ=$BIN/obj
mkdir -p "$OBJ"
objs=""
compile() {
  # compile_one SRC OBJNAME (recompiles when the source or a header is newer)
  src=$1; o=$OBJ/$2.o
  if [ ! -f "$o" ] || [ -n "$(find "$src" "$HERE/src" "$COMMON" -newer "$o" \( -name '*.cpp' -o -name '*.hpp' \) -print -quit 2>/dev/null)" ]; then
    $CXX $CXXFLAGS -c "$src" -o "$o"
  fi
}
for name in pyfloat rational json util ctx; do compile "$COMMON/$name.cpp" "common_$name"; done
for name in pynum geom exact bern d4common d4main order_stat typed assemble pyrandom testkit steps45; do compile "$HERE/src/$name.cpp" "$name"; done
LIBOBJ=""
for o in common_pyfloat common_rational common_json common_util common_ctx pynum geom exact bern d4common d4main order_stat typed assemble pyrandom testkit steps45; do LIBOBJ="$LIBOBJ $OBJ/$o.o"; done
build() {
  out=$1; shift
  srcs=""
  for s in "$@"; do srcs="$srcs $HERE/$s"; done
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS $srcs $LIBOBJ $LDFLAGS -o "$BIN/$out"
}
TARGETS=${*:-verify_order_stat verify_typed assemble link_base verify_all test_verifier test_controls test_assemble check_d4_target current_d4 diff_tests}
frontier_obj() {
  # frontier_obj census|shipped: frontier_link.cpp compiled for one variant, object path in FRONTIER_OBJ
  if [ "$1" = census ]; then extra="-DD4_WITH_CENSUS -I$GRAPH_SRC"; else extra=""; fi
  FRONTIER_OBJ=$OBJ/frontier_link_$1.o
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS $extra -c "$HERE/src/frontier_link.cpp" -o "$FRONTIER_OBJ"
}
need_census() {
  [ -f "$GRAPH_LIB" ] || { echo "census library $GRAPH_LIB not found: run sh $HERE/../graph/build.sh lib (or set GRAPH_LIB)" >&2; exit 3; }
}
for t in $TARGETS; do
  case $t in
    verify_order_stat) build verify_order_stat src/verify_order_stat_main.cpp ;;
    verify_typed) build verify_typed src/verify_typed_main.cpp ;;
    assemble) build assemble src/assemble_main.cpp ;;
    verify_all) build verify_all src/verify_all.cpp ;;
    test_verifier) build test_verifier src/test_verifier.cpp ;;
    test_controls) build test_controls src/test_controls.cpp ;;
    test_assemble) build test_assemble src/test_assemble.cpp ;;
    link_base) build link_base src/link_base.cpp ;;
    diff_tests) build diff_tests tests/diff_tests.cpp ;;
    check_d4_target) need_census; frontier_obj census; (CXXFLAGS="$CXXFLAGS -DD4_MAIN_CHECK_TARGET -DD4_WITH_CENSUS -I$GRAPH_SRC"; LIBOBJ="$LIBOBJ $FRONTIER_OBJ $GRAPH_LIB"; build check_d4_target src/steps45_main.cpp) ;;
    current_d4) need_census; frontier_obj census; (CXXFLAGS="$CXXFLAGS -DD4_MAIN_CURRENT -DD4_WITH_CENSUS -I$GRAPH_SRC"; LIBOBJ="$LIBOBJ $FRONTIER_OBJ $GRAPH_LIB"; build current_d4 src/steps45_main.cpp) ;;
    check_d4_target_shipped) frontier_obj shipped; (CXXFLAGS="$CXXFLAGS -DD4_MAIN_CHECK_TARGET"; LIBOBJ="$LIBOBJ $FRONTIER_OBJ"; build check_d4_target_shipped src/steps45_main.cpp) ;;
    current_d4_shipped) frontier_obj shipped; (CXXFLAGS="$CXXFLAGS -DD4_MAIN_CURRENT"; LIBOBJ="$LIBOBJ $FRONTIER_OBJ"; build current_d4_shipped src/steps45_main.cpp) ;;
    *) echo "unknown target $t" >&2; exit 2 ;;
  esac
done
echo "BUILD OK: $BIN"
