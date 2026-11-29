#!/bin/sh
# Full D5 or D6 check into a new output directory, with the independent controls started beside the
# replay. Build first (sh verify/cpp/build.sh), then run from the package folder (preprints/D5-D7):
#   sh verify/cpp/run_d5_d6.sh 5 OUT_DIR [JOBS]
#   sh verify/cpp/run_d5_d6.sh 6 OUT_DIR
# Seven steps. Each step's exit code goes to OUT_DIR/exit_codes.txt and the script exits 0 only if
# every step exits 0. The (T) domain controls test dimension N only. The guard, (T) domain, environment
# and NaN controls read the package alone, not the replay output, so they start first and run while the
# replay runs. The endpoint and the endpoint controls still wait for the replay. The controls use up to
# three extra cores for a few minutes. The environment controls set the floating-point control register
# (AArch64 and x86-64); on another CPU they exit 1 and the run fails.
set -u
N=${1:?usage: run_d5_d6.sh 5|6 OUT_DIR [JOBS]}
OUT=${2:?usage: run_d5_d6.sh 5|6 OUT_DIR [JOBS]}
JOBS=${3:-2}
BIN=verify/cpp/bin
if [ "$N" != 5 ] && [ "$N" != 6 ]; then echo "dimension must be 5 or 6"; exit 2; fi
if [ ! -f "data/D$N/D${N}_BONF_R8_5_2BLK.json" ] || [ ! -f verify/cpp/build.sh ]; then
  echo "run from the package folder preprints/D5-D7"; exit 2
fi
if [ ! -x "$BIN/check_endpoint" ]; then echo "C++ checkers are not built (sh verify/cpp/build.sh)"; exit 2; fi
if [ -e "$OUT" ]; then echo "refusing: $OUT exists (use a new directory)"; exit 2; fi
mkdir -p "$OUT"
overall=0
# run NAME COMMAND...: run one step, write NAME.log and NAME.rc (the exit code and the seconds).
run() {
  name=$1; shift
  t0=$(date +%s)
  "$@" > "$OUT/$name.log" 2>&1
  echo "$? $(( $(date +%s) - t0 ))" > "$OUT/$name.rc"
}
# report NAME: copy the step's exit code to exit_codes.txt; a missing record counts as a failure.
report() {
  if [ -f "$OUT/$1.rc" ]; then read rc secs < "$OUT/$1.rc"; else rc=1; secs=0; fi
  echo "$1 exit=$rc seconds=$secs" | tee -a "$OUT/exit_codes.txt"
  [ "$rc" -ne 0 ] && overall=1
}
run guard_controls "$BIN/test_guard" --dims "$N" --out "$OUT/guard_controls.json" &
run t_domain_controls "$BIN/t_domain_controls" "$OUT/t_domain_controls.json" --dims "$N" &
run environment_controls "$BIN/test_environment" &
run nan_core_control "$BIN/test_nan_core" &
if [ "$N" = 5 ]; then
  run replay "$BIN/replay_fresh_d5_partition" run --out "$OUT/replay" --jobs "$JOBS"
else
  run replay "$BIN/replay_fresh_d6_monolithic" --out "$OUT/replay"
fi
report replay
run endpoint "$BIN/check_endpoint" "$N" "$OUT/replay"
report endpoint
# The endpoint controls alter one replay record at a time, so they run only on an output that passed.
if [ "$overall" -eq 0 ]; then
  run endpoint_controls "$BIN/endpoint_controls" "$N" "$OUT/replay"
  report endpoint_controls
else
  echo "endpoint_controls skipped (replay or endpoint failed)" | tee -a "$OUT/exit_codes.txt"
fi
wait
report guard_controls
report t_domain_controls
report environment_controls
report nan_core_control
rm -f "$OUT"/*.rc
echo "overall exit=$overall" | tee -a "$OUT/exit_codes.txt"
exit $overall
