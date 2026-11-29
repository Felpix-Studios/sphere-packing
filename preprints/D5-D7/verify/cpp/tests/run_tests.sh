#!/bin/sh
# Tests of the C++ checkers that need no driver run and no other program. Run from the package folder
# (the one that holds data/ and verify/), after  sh verify/cpp/build.sh
#   sh verify/cpp/tests/run_tests.sh WORKDIR
# WORKDIR is a new folder for the logs. Each step prints PASS or FAIL; the script exits with the number of
# failed steps.
#
# 1. Differential unit tests. tests/data holds cases recorded from the Python checkers that earlier versions of
#    this package shipped (Python 3.14, python-flint 0.9.0, NumPy 2.5): inputs and the exact outputs. The C++
#    functions must reproduce every output: Fractions as strings, binary64 by bit pattern, Arb balls by exact
#    midpoint and radius, exceptions by class and message. The files are small samples (each under 1 MB);
#    they cover every function group of the original test sets except the whole-component and whole-certificate
#    cases of D7, which were too large to ship.
# 2. Negative controls that read the package only: the guard, the run-time environment, the NaN core, the
#    certificate controls of each dimension, the endpoint transport, the D7 controls and the D7 geometry test.
# 3. The NDEBUG builds (the analog of a stripped-assertion run) must refuse.
# The (T) domain controls, the endpoint controls and the replays run inside the drivers, not here.
set -u
W=${1:?usage: run_tests.sh WORKDIR}
B=verify/cpp/bin
D=verify/cpp/tests/data
if [ -e "$W" ]; then echo "refusing: $W exists"; exit 2; fi
if [ ! -f "$D/common_cases.json" ] || [ ! -x "$B/common_selftest" ]; then
  echo "run from the package folder after sh verify/cpp/build.sh"; exit 2
fi
mkdir -p "$W"
fails=0
step() { # step NAME COMMAND...: run, log to WORKDIR/NAME.log, print PASS or FAIL
  name=$1; shift
  if "$@" > "$W/$name.log" 2>&1; then echo "PASS $name"; else echo "FAIL $name (see $W/$name.log)"; fails=$((fails + 1)); fi
}
refuses() { # refuses NAME COMMAND...: the command must fail and say "run without -O"
  name=$1; shift
  if "$@" > "$W/$name.log" 2>&1; then echo "FAIL $name (accepted)"; fails=$((fails + 1))
  elif grep -q "run without -O" "$W/$name.log"; then echo "PASS $name"
  else echo "FAIL $name (see $W/$name.log)"; fails=$((fails + 1)); fi
}

# 1. differential unit tests
step common_selftest "$B/common_selftest" "$D/common_cases.json"
step d5_unit_test "$B/d5_unit_test" "$D/d5_cases.json"
step d6_selftest "$B/d6_selftest" "$D/d6_cases.json"
step d7_selftest "$B/d7_selftest" "$D/d7_cases.jsonl" data/D7/D7_BONF_z160c_r2.json
step d7_endpoint_units "$B/d7_endpoint_units" "$D/d7_endpoint_cases.jsonl"
step d7_stale_identity sh verify/cpp/tests/d7_stale_identity.sh

# 2. negative controls
step environment_controls "$B/test_environment"
step nan_core_control "$B/test_nan_core"
step guard_controls_d5 "$B/test_guard" --dims 5 --out "$W/guard_d5.json"
step guard_controls_d6 "$B/test_guard" --dims 6 --out "$W/guard_d6.json"
step certificate_controls_d5 "$B/test_d5_bonferroni"
step certificate_controls_d6 "$B/test_d6_bonferroni" data/D6/D6_BONF_R8_5_2BLK.json
step endpoint_transport_d6 "$B/test_d6_endpoint_transport"
step controls_d7 "$B/test_controls_d7" data/D7/D7_BONF_z160c_r2.json "$W/controls_d7.json"
step geometry_d7 "$B/test_geometry_d7"

# 3. NDEBUG builds refuse
refuses ndebug_guard "$B/test_guard_ndebug" --dims 5 --out "$W/ndebug_guard.json"
refuses ndebug_verify_d7 "$B/verify_d7_ndebug" data/D7/D7_BONF_z160c_r2.json
refuses ndebug_global_d5 "$B/check_d5_global_passage_ndebug" "$W/none.json" "$W/ndebug_global_d5.json"
refuses ndebug_global_d6 "$B/check_d6_global_passage_ndebug" "$W/none.json" "$W/ndebug_global_d6.json"

echo "failed steps: $fails"
exit $fails
