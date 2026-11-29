#!/bin/sh
# Unit tests of the step 26 units. Each program prints `CASE name value` lines. tests/golden/ holds the lines that the Python
# producer code of the November 24 replay printed for the same cases, frozen once:
#   joint.txt, sign.txt, price_base.txt, stage_units.txt   the output of core_test, sign_test, price_base_test, stage_unit_test
#   chain_units.txt   1,321 of the 1,479 lines of chain_unit_test (the 158 lines longer than 2,000 characters are left out)
#   core_orbits.txt   the canonical classes of the graphs of the core and tag units, made with pynauty; core_orbits_test checks
#                     that the own canonical form of core_orbits.cpp is in bijection with them
# The output of each C++ program must contain every golden line (equal to the file for the four short ones).
#   sh verify/cpp/slack/tests/run_twins.sh
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
PKG=$(cd "$HERE/../../.." && pwd)
G=$HERE/tests/golden
sh "$HERE/build.sh" core_test sign_test stage_unit_test price_base_test chain_unit_test core_orbits_test > /dev/null
OUT=${TMPDIR:-/tmp}/d4_twins.$$
mkdir -p "$OUT"
fail=0
for pair in core_test:joint.txt sign_test:sign.txt stage_unit_test:stage_units.txt price_base_test:price_base.txt; do
  prog=${pair%%:*}; gold=${pair#*:}
  if "$HERE/bin/$prog" "$PKG" > "$OUT/$gold" && cmp -s "$OUT/$gold" "$G/$gold"; then echo "PASS  $prog equals golden/$gold"; else echo "FAIL  $prog failed or differs from golden/$gold"; fail=1; fi
done
# every golden line must occur in the output: sort both, then list the golden lines that the output lacks (comm -13)
if "$HERE/bin/chain_unit_test" "$PKG" > "$OUT/chain_units.txt" && [ -s "$OUT/chain_units.txt" ] &&
   LC_ALL=C sort "$OUT/chain_units.txt" > "$OUT/chain_sorted.txt" && LC_ALL=C sort "$G/chain_units.txt" > "$OUT/golden_sorted.txt" &&
   comm -13 "$OUT/chain_sorted.txt" "$OUT/golden_sorted.txt" > "$OUT/chain_missing.txt" && [ ! -s "$OUT/chain_missing.txt" ]; then
  echo "PASS  chain_unit_test prints every line of golden/chain_units.txt ($(wc -l < "$G/chain_units.txt" | tr -d ' ') lines)"
else
  echo "FAIL  chain_unit_test lacks a line of golden/chain_units.txt"; fail=1
fi
if "$HERE/bin/core_orbits_test" "$G/core_orbits.txt" > "$OUT/core_orbits.out" && [ "$(tail -1 "$OUT/core_orbits.out")" = "36 core tables, 7665 tagged graphs, 0 failures" ]; then
  echo "PASS  core_orbits_test: own canonical form agrees with golden/core_orbits.txt"
else
  echo "FAIL  core_orbits_test"; fail=1
fi
rm -rf "$OUT"
[ "$fail" = 0 ]
