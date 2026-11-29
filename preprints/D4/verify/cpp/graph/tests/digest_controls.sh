#!/bin/sh
# Negative controls of the constants that replaced the Python files in the graph steps. Each control damages one recorded digest in a
# scratch copy of the evidence folder (or feeds a wrong digest to the comparison itself) and requires the step to reject it.
#   1. Steps 07 and 24: the receipt d4/fresh/result.json records the SHA-256 of the census producer in sha256.producer. The steps
#      compare it with the constant PRODUCER_SHA256. A positive control (step 07 passes on the undamaged copy) comes first.
#   2. Step 11: its output carries the SHA-256 of the former catalogue verifier in source_sha256, and the driver requires the output to
#      equal the shipped receipt D4/freepart-verified.json. The output must equal the receipt, and must differ from a receipt whose
#      recorded digest was changed.
#   3. Step 25: `d4graph s25_dump former_digest NAME SHA` compares a digest that the receipt of the six W288 graphs records for a former
#      producer file with the constant. The right digest is accepted. A changed digest, a digest of another file and an unknown name
#      are refused.
#   sh verify/cpp/graph/tests/digest_controls.sh WORKDIR      (after sh verify/cpp/graph/build.sh; WORKDIR must not exist)
set -u
HERE=$(cd "$(dirname "$0")/.." && pwd)
PKG=$(cd "$HERE/../../.." && pwd)
WORK=${1:?usage: digest_controls.sh WORKDIR}
[ ! -e "$WORK" ] || { echo "$WORK exists" >&2; exit 2; }
[ -x "$HERE/bin/d4graph" ] || { echo "build d4graph first" >&2; exit 2; }
X=$WORK/X
mkdir -p "$X/verify/cpp/graph/bin" || exit 2
cp -R "$PKG/verify/graph" "$X/verify/graph" || exit 2
cp "$HERE/bin/d4graph" "$X/verify/cpp/graph/bin/d4graph" || exit 2
BIN=$X/verify/cpp/graph/bin/d4graph
RES=$(cd "$X" && find verify/graph -path '*checkpoint8-verification/d4/fresh/result.json')
FPV=$(cd "$X" && find verify/graph -name freepart-verified.json)
AUDIT=$(cd "$X" && find verify/graph -name d4_t13_W288_six_graphs_independent_audit.json)
[ "$(echo "$RES" | wc -l | tr -d ' ')" = 1 ] && [ "$(echo "$FPV" | wc -l | tr -d ' ')" = 1 ] && [ "$(echo "$AUDIT" | wc -l | tr -d ' ')" = 1 ] ||
  { echo "expected one result.json, one freepart-verified.json and one audit receipt" >&2; exit 2; }
cp "$X/$RES" "$WORK/result.orig"
cp "$X/$FPV" "$WORK/fpv.orig"
fail=0
pass() { echo "PASS  $1"; }
bad() { echo "FAIL  $1"; fail=1; }
flip_first_digit() {  # flip_first_digit FILE PATTERN: change the first hex digit of the 64-digit value on the first line matching PATTERN
  c=$(grep "$2" "$1" | head -1 | sed 's/.*"\([0-9a-f]\)[0-9a-f]\{63\}".*/\1/')
  if [ "$c" = 0 ]; then d=1; else d=0; fi
  sed "/$2/s/\"$c\([0-9a-f]\{63\}\)\"/\"$d\1\"/" "$1" > "$1.new" && mv "$1.new" "$1"
}
# 1. census producer digest
"$BIN" step07 > "$WORK/s07.ok" 2> "$WORK/s07.ok.err" && pass "step 07 accepts the undamaged receipt" || bad "step 07 rejects the undamaged receipt"
flip_first_digit "$X/$RES" '"producer"'
for step in step07 step24; do
  "$BIN" $step > "$WORK/$step.out" 2> "$WORK/$step.err"
  code=$?
  if [ "$code" != 0 ] && grep -q 'producer digest' "$WORK/$step.err"; then pass "$step rejects a changed producer digest"; else bad "$step did not reject a changed producer digest (exit $code)"; fi
done
cp "$WORK/result.orig" "$X/$RES"
# 2. catalogue verifier digest
"$BIN" step11 --seed 9 > "$WORK/s11.out" 2> "$WORK/s11.err" || bad "step 11 failed on the undamaged copy"
if cmp -s "$WORK/s11.out" "$X/$FPV"; then pass "step 11 output equals the shipped receipt"; else bad "step 11 output differs from the shipped receipt"; fi
flip_first_digit "$X/$FPV" '"source_sha256"'
if cmp -s "$WORK/s11.out" "$X/$FPV"; then bad "step 11 output equals a receipt with a changed source_sha256"; else pass "step 11 output differs from a receipt with a changed source_sha256"; fi
cp "$WORK/fpv.orig" "$X/$FPV"
# 3. step 25 table of former producer files
good() {  sed -n "s/.*\"$1\": \"\([0-9a-f]\{64\}\)\".*/\1/p" "$X/$AUDIT" | head -1; }
other=$(good t9_W289_cnf.py)
for name in t13_W288_typed_cnf.py t13_W288_typed_cnf_v2.py t13_W288_neighbor_constraints.py t13_W288_neighbor_constraints_explore.py t9_W289_cnf.py; do
  sha=$(good $name)
  [ "${#sha}" = 64 ] || { bad "no digest for $name in the audit receipt"; continue; }
  c=$(echo "$sha" | cut -c1); if [ "$c" = 0 ]; then d=1; else d=0; fi
  changed=$d$(echo "$sha" | cut -c2-)
  [ "$("$BIN" s25_dump former_digest "$name" "$sha")" = 1 ] && pass "former digest of $name accepted" || bad "former digest of $name refused"
  [ "$("$BIN" s25_dump former_digest "$name" "$changed")" = 0 ] && pass "changed digest of $name refused" || bad "changed digest of $name accepted"
  if [ "$name" != t9_W289_cnf.py ]; then
    [ "$("$BIN" s25_dump former_digest "$name" "$other")" = 0 ] && pass "digest of another file for $name refused" || bad "digest of another file for $name accepted"
  fi
done
[ "$("$BIN" s25_dump former_digest not_a_producer.py "$other")" = 0 ] && pass "unknown file name refused" || bad "unknown file name accepted"
[ "$fail" = 0 ]
