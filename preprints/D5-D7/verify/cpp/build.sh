#!/bin/sh
# Build the C++ checkers into verify/cpp/bin. Run from anywhere:
#   sh verify/cpp/build.sh
# Needs a C++17 compiler (GCC 11 or newer, or clang) and FLINT 3 with GMP and MPFR. buildenv.sh lists the
# environment variables (CXX, FLINT_PREFIX, ...) and how FLINT is found.
# Flags: strict IEEE binary64 (no fast-math, no FMA contraction); warnings are errors with clang.
# The pinned polynomial core verify/D{5,6}/polynomial_core.cpp is not built here: the checkers
# compile it afresh at run time with $CXX (else the compiler that built them).
#
# Per-dimension parts. D6/build.inc.sh and D7/build.inc.sh, when present, are sourced by this script
# at the marked places. They may use compile NAME_SRC NAME_OBJ, link OUT OBJECTS..., and the variables
# COMMON_OBJ and D5_OBJ, and they set:
#   D6_OBJ   object files of the D6 checker library that the shared programs link (D6/d6.cpp, D6/dims6.cpp)
#   DEFS     extra preprocessor flags for everything compiled after the include; the D6 part adds
#            -DHAVE_D6=1, which makes dims.cpp and test_environment.cpp use the D6 functions
#   D7_OBJ   likewise for D7
# They also build their own programs into bin/.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/buildenv.sh"
BIN=$HERE/bin
OBJ=$HERE/bin/obj
mkdir -p "$BIN" "$OBJ"
setup_build "$OBJ" build.sh
DEFS=""
compile() {  # compile SRC into OBJ/NAME.o
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS $DEFS -c "$HERE/$1" -o "$OBJ/$2.o"
}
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
D6_OBJ=""
D7_OBJ=""
# --- D6 part
if [ -f "$HERE/D6/build.inc.sh" ]; then . "$HERE/D6/build.inc.sh"; fi
compile replay/canon5.cpp canon5
compile replay/stages.cpp stages
compile replay/dims.cpp dims
compile replay/polymeta.cpp polymeta
REPLAY_OBJ="$OBJ/canon5.o $OBJ/stages.o $OBJ/dims.o $OBJ/polymeta.o $D6_OBJ"
# --- D7 part
if [ -f "$HERE/D7/build.inc.sh" ]; then . "$HERE/D7/build.inc.sh"; fi
link() {  # link OUT from object files
  out=$1; shift
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS "$@" $LDFLAGS -o "$BIN/$out"
}
compile tests/common_selftest.cpp common_selftest
link common_selftest "$OBJ/common_selftest.o" $COMMON_OBJ
compile D5/verify_d5_main.cpp verify_d5_main
link verify_d5 "$OBJ/verify_d5_main.o" $D5_OBJ $COMMON_OBJ
compile tests/d5_unit_test.cpp d5_unit_test
link d5_unit_test "$OBJ/d5_unit_test.o" $D5_OBJ $COMMON_OBJ
compile D5/check_d5_global_passage.cpp check_d5_global_passage
link check_d5_global_passage "$OBJ/check_d5_global_passage.o" $COMMON_OBJ
# The same source built with NDEBUG: which the checker must refuse.
$CXX $CXXFLAGS $DEFS -DNDEBUG -c "$HERE/D5/check_d5_global_passage.cpp" -o "$OBJ/check_d5_global_passage_ndebug.o"
link check_d5_global_passage_ndebug "$OBJ/check_d5_global_passage_ndebug.o" $COMMON_OBJ
compile D5/test_d5_global_passage.cpp test_d5_global_passage
link test_d5_global_passage "$OBJ/test_d5_global_passage.o" $COMMON_OBJ
compile D5/test_d5_bonferroni.cpp test_d5_bonferroni
link test_d5_bonferroni "$OBJ/test_d5_bonferroni.o" $D5_OBJ $COMMON_OBJ
compile replay/audit_t_components5.cpp audit_t_components5
link audit_t_components5 "$OBJ/audit_t_components5.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
compile replay/verify_stages_transfer_main.cpp verify_stages_transfer_main
link verify_stages_transfer "$OBJ/verify_stages_transfer_main.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
compile replay/test_three_shell_coverage.cpp test_three_shell_coverage
link test_three_shell_coverage "$OBJ/test_three_shell_coverage.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
compile replay/replay_fresh_d5_partition.cpp replay_fresh_d5_partition
link replay_fresh_d5_partition "$OBJ/replay_fresh_d5_partition.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
compile replay/check_endpoint.cpp check_endpoint
link check_endpoint "$OBJ/check_endpoint.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
compile controls/endpoint_controls.cpp endpoint_controls
link endpoint_controls "$OBJ/endpoint_controls.o" $COMMON_OBJ
compile controls/test_nan_core.cpp test_nan_core
link test_nan_core "$OBJ/test_nan_core.o" $COMMON_OBJ
compile controls/test_environment.cpp test_environment
link test_environment "$OBJ/test_environment.o" $D5_OBJ $D6_OBJ $COMMON_OBJ
compile controls/test_guard.cpp test_guard
link test_guard "$OBJ/test_guard.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
# The NDEBUG child of the guard controls: the lemma module and the guard program built with NDEBUG.
$CXX $CXXFLAGS $DEFS -DNDEBUG -c "$HERE/common/polylemma.cpp" -o "$OBJ/polylemma_ndebug.o"
$CXX $CXXFLAGS $DEFS -DNDEBUG -c "$HERE/controls/test_guard.cpp" -o "$OBJ/test_guard_ndebug.o"
COMMON_NDEBUG_OBJ="$OBJ/pyfloat.o $OBJ/rational.o $OBJ/json.o $OBJ/util.o $OBJ/ctx.o $OBJ/polylemma_ndebug.o"
link test_guard_ndebug "$OBJ/test_guard_ndebug.o" $REPLAY_OBJ $D5_OBJ $COMMON_NDEBUG_OBJ
compile controls/t_domain_controls.cpp t_domain_controls
link t_domain_controls "$OBJ/t_domain_controls.o" $REPLAY_OBJ $D5_OBJ $COMMON_OBJ
if [ -n "$D6_OBJ" ]; then echo "D6 linked: yes"; else echo "D6 linked: no"; fi
if [ -n "$D7_OBJ" ]; then echo "D7 linked: yes"; else echo "D7 linked: no"; fi
echo "BUILD OK: $BIN"
echo "compiler: $($CXX --version | head -1)"
echo "flags: $CXXFLAGS"
