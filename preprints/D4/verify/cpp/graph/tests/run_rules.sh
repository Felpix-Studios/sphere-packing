#!/bin/sh
# Golden test of the 49-rule census chain. `d4graph rules_check` reads queries (`e t d1..d22`, one per line) and prints, for each,
# the values of the anchor, induced, class and amplified bounds and the 47 rule predicates. tests/golden/rules_ref.txt holds the
# values that the Python census producer gave for the 5,403 queries of tests/golden/rules_cases.txt (every third query of the 16,207
# of the port tests). The output of the C++ must equal the file byte for byte.
#   sh verify/cpp/graph/tests/run_rules.sh      (after sh verify/cpp/graph/build.sh)
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
"$HERE/bin/d4graph" rules_check < "$HERE/tests/golden/rules_cases.txt" > "$HERE/bin/rules_check.out"
if cmp -s "$HERE/bin/rules_check.out" "$HERE/tests/golden/rules_ref.txt"; then
  echo "rules_check: IDENTICAL to tests/golden/rules_ref.txt ($(wc -l < "$HERE/tests/golden/rules_ref.txt" | tr -d ' ') queries)"
  rm -f "$HERE/bin/rules_check.out"
else
  echo "rules_check: DIFFERS from tests/golden/rules_ref.txt (output kept in bin/rules_check.out)" >&2
  exit 1
fi
