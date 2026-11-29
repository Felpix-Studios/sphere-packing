#!/bin/sh
# Build the dimension 6 C++ programs into verify/cpp/bin, objects in verify/cpp/bin/obj_d6.
# It shares no output file with build.sh: run either one, in any order. build.sh runs this script through
# D6/build.inc.sh and then builds the shared programs (stage consumer, guard, endpoint, ...) with D6 linked in.
# On its own this script builds the D6-only programs: verify_d6, check_d6_global_passage, test_d6_global_passage,
# test_d6_endpoint_transport, check_d6_fresh_global_controls, test_d6_bonferroni, run_monolithic_t_d6,
# audit_polynomial_lemma_metadata_d6, replay_fresh_d6_monolithic, and the test program d6_selftest.
# The replay needs the shared programs of build.sh to run.
#   sh verify/cpp/build_d6.sh
# Needs a C++17 compiler (GCC 11 or newer, or clang) and FLINT 3 with GMP and MPFR; see buildenv.sh.
# Same flags as build.sh: strict IEEE binary64 (no fast-math, no FMA contraction).
# The pinned polynomial core verify/D6/polynomial_core.cpp is not built here: the checker compiles it
# afresh at run time with $CXX (else the compiler that built it).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/buildenv.sh"
BIN=$HERE/bin
OBJ=$HERE/bin/obj_d6
mkdir -p "$BIN" "$OBJ"
setup_build "$OBJ" build_d6.sh
compile() {  # compile SRC (relative to verify/cpp, or absolute) into OBJ/NAME.o
  case $1 in /*) src=$1 ;; *) src=$HERE/$1 ;; esac
  $CXX $CXXFLAGS -c "$src" -o "$OBJ/$2.o"
}
compile_ndebug() {  # the same source built with NDEBUG, the checker must refuse it
  case $1 in /*) src=$1 ;; *) src=$HERE/$1 ;; esac
  $CXX $CXXFLAGS -DNDEBUG -c "$src" -o "$OBJ/$2.o"
}
link() {  # link OUT from object files
  out=$1; shift
  # shellcheck disable=SC2086
  $CXX $CXXFLAGS "$@" $LDFLAGS -o "$BIN/$out"
}
compile common/pyfloat.cpp pyfloat
compile common/rational.cpp rational
compile common/json.cpp json
compile common/util.cpp util
compile common/ctx.cpp ctx
compile common/polylemma.cpp polylemma
COMMON_OBJ="$OBJ/pyfloat.o $OBJ/rational.o $OBJ/json.o $OBJ/util.o $OBJ/ctx.o $OBJ/polylemma.o"
# D5 objects: the D6 checker reuses its identical functions, and the shared replay code names its types.
compile D5/d5.cpp d5
compile D5/d5_cert.cpp d5_cert
D5_OBJ="$OBJ/d5.o $OBJ/d5_cert.o"
compile D6/d6.cpp d6
D6_OBJ="$OBJ/d6.o"
compile D6/verify_d6_main.cpp verify_d6_main
link verify_d6 "$OBJ/verify_d6_main.o" $D6_OBJ $D5_OBJ $COMMON_OBJ
compile tests/d6_selftest.cpp d6_selftest
link d6_selftest "$OBJ/d6_selftest.o" $D6_OBJ $D5_OBJ $COMMON_OBJ
compile D6/check_d6_global_passage.cpp check_d6_global_passage
link check_d6_global_passage "$OBJ/check_d6_global_passage.o" $COMMON_OBJ
# The same source built with NDEBUG: which the checker must refuse.
compile_ndebug D6/check_d6_global_passage.cpp check_d6_global_passage_ndebug
link check_d6_global_passage_ndebug "$OBJ/check_d6_global_passage_ndebug.o" $COMMON_OBJ
compile D6/test_endpoint_transport.cpp test_d6_endpoint_transport
link test_d6_endpoint_transport "$OBJ/test_d6_endpoint_transport.o" $D6_OBJ $D5_OBJ $COMMON_OBJ
compile D6/global_tests.cpp d6_global_tests
compile D6/test_d6_global_passage_main.cpp test_d6_global_passage_main
link test_d6_global_passage "$OBJ/test_d6_global_passage_main.o" "$OBJ/d6_global_tests.o" $COMMON_OBJ
compile replay/check_d6_fresh_global_controls.cpp check_d6_fresh_global_controls
link check_d6_fresh_global_controls "$OBJ/check_d6_fresh_global_controls.o" "$OBJ/d6_global_tests.o" $COMMON_OBJ
compile D6/test_d6_bonferroni.cpp test_d6_bonferroni
link test_d6_bonferroni "$OBJ/test_d6_bonferroni.o" $D6_OBJ $D5_OBJ $COMMON_OBJ
# ---- replay layer. The shared programs are compiled from the unchanged sources; dims.cpp with HAVE_D6 calls D6/dims6.cpp.
compile replay/canon6.cpp canon6
$CXX $CXXFLAGS -DHAVE_D6=1 -c "$HERE/D6/dims6.cpp" -o "$OBJ/dims6.o"
compile replay/stages.cpp stages
$CXX $CXXFLAGS -DHAVE_D6=1 -c "$HERE/replay/dims.cpp" -o "$OBJ/dims.o"
compile replay/canon5.cpp canon5
compile replay/polymeta.cpp polymeta
REPLAY_OBJ="$OBJ/canon6.o $OBJ/dims6.o $OBJ/dims.o $OBJ/stages.o $OBJ/canon5.o $OBJ/polymeta.o"
compile replay/run_monolithic_t_d6.cpp run_monolithic_t_d6
link run_monolithic_t_d6 "$OBJ/run_monolithic_t_d6.o" $REPLAY_OBJ $D6_OBJ $D5_OBJ $COMMON_OBJ
compile replay/audit_polynomial_lemma_metadata_d6.cpp audit_polynomial_lemma_metadata_d6
link audit_polynomial_lemma_metadata_d6 "$OBJ/audit_polynomial_lemma_metadata_d6.o" $REPLAY_OBJ $D6_OBJ $D5_OBJ $COMMON_OBJ
$CXX $CXXFLAGS -c "$HERE/replay/replay_fresh_d6_monolithic.cpp" -o "$OBJ/replay_fresh_d6_monolithic.o"
link replay_fresh_d6_monolithic "$OBJ/replay_fresh_d6_monolithic.o" $REPLAY_OBJ $D6_OBJ $D5_OBJ $COMMON_OBJ
# The shared programs the replay calls (verify_stages_transfer, test_three_shell_coverage) and the shared controls
# (test_guard, t_domain_controls, test_environment, test_nan_core, check_endpoint, endpoint_controls) are built by
# build.sh, which sources D6/build.inc.sh: that include runs this script and links D6/d6.cpp, D6/dims6.cpp and
# replay/canon6.cpp into them, so they take the dimension as an argument as the Python programs do.
echo "BUILD D6 OK: $BIN"
echo "compiler: $($CXX --version | head -1)"
echo "flags: $CXXFLAGS"
