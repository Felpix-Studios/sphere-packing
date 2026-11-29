#!/bin/sh
# Build the D4 graph-step checkers (steps 06 to 25 of verify/run_all.py) into verify/cpp/graph/bin.
#   sh verify/cpp/graph/build.sh          the binary bin/d4graph
#   sh verify/cpp/graph/build.sh lib      only bin/libd4graph.a: every object of src/*.cpp except main.o and none of
#                                         the common/ objects (each consumer links common/ itself). Header for
#                                         consumers: src/frontier_api.hpp (the census replay, frontier.audit()).
# Needs a C++17 compiler and FLINT 3 with GMP and MPFR (Homebrew: brew install flint).
# Flags: strict IEEE binary64 (no fast-math, no FMA contraction), warnings as errors.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
COMMON=${COMMON:-$HERE/../common}
. "$HERE/../buildenv.sh"
setup_build
CXXFLAGS="$CXXFLAGS_BASE -I$COMMON -I$HERE/src $FLINT_INC $LZMA_INC"
LDFLAGS="$FLINT_LIBS $LZMA_LIBS $LDFLAGS_BASE"
BIN=$HERE/bin
OBJ=$BIN/obj
mkdir -p "$OBJ"
compile() {
  src=$1; o=$OBJ/$2.o
  if [ ! -f "$o" ] || [ -n "$(find "$src" "$HERE/src" "$COMMON" -newer "$o" \( -name '*.cpp' -o -name '*.hpp' \) -print -quit 2>/dev/null)" ]; then
    $CXX $CXXFLAGS -c "$src" -o "$o"
  fi
}
for name in pyfloat rational json util ctx; do compile "$COMMON/$name.cpp" "common_$name"; done
SRCS=$(cd "$HERE/src" && ls *.cpp | sed 's/\.cpp$//')
LIBOBJ="$OBJ/common_pyfloat.o $OBJ/common_rational.o $OBJ/common_json.o $OBJ/common_util.o $OBJ/common_ctx.o"
for name in $SRCS; do
  compile "$HERE/src/$name.cpp" "$name"
  LIBOBJ="$LIBOBJ $OBJ/$name.o"
done
if [ "${1:-}" = lib ]; then
  GOBJ=""
  for name in $SRCS; do
    if [ "$name" != main ]; then GOBJ="$GOBJ $OBJ/$name.o"; fi
  done
  rm -f "$BIN/libd4graph.a"
  # shellcheck disable=SC2086
  ar rcs "$BIN/libd4graph.a" $GOBJ
  echo "BUILD OK: $BIN/libd4graph.a"
else
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS $LIBOBJ $LDFLAGS -o "$BIN/d4graph"
  echo "BUILD OK: $BIN/d4graph"
fi
