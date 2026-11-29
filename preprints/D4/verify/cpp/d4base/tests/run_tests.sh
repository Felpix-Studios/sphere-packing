#!/bin/sh
# Unit tests and negative controls of the C++ checkers of steps 1 to 5.
#   sh verify/cpp/d4base/tests/run_tests.sh SCRATCH_DIR
# 1. diff_tests compares the C++ functions with the frozen cases in tests/cases.txt. The cases were made once, by the Python
#    checkers that earlier versions of the package shipped: one line per case, binary64 results as hex, rationals as n/d,
#    Arb balls as the exact midpoint and radius. The file is a sample of 658 of the 34,690 distinct cases of the port tests.
# 2. test_verifier and test_controls run the negative controls of the order-statistic and typed-certificate checkers.
# test_assemble needs the output folder of step 1 and is run on its own: bin/test_assemble OUT_DIR.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
SCRATCH=${1:?usage: run_tests.sh SCRATCH_DIR}
mkdir -p "$SCRATCH"
sh "$HERE/build.sh" verify_order_stat verify_typed assemble link_base verify_all test_verifier test_controls test_assemble diff_tests
"$HERE/bin/diff_tests" "$HERE/tests/cases.txt"
TMPDIR=$SCRATCH "$HERE/bin/test_verifier"
TMPDIR=$SCRATCH "$HERE/bin/test_controls"
