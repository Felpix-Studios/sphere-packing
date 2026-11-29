#!/bin/sh
# Negative controls of the constants that replaced the Python files in step 26. The sealed replay recorded the size and SHA-256 of
# seven Python verifier files in a MANIFEST.json, and the checker compares each recorded entry with the values that the files had.
# Each control damages one recorded value in a scratch copy of the evidence folder and requires check_d4_slack to reject it:
# the SHA-256 of each of the seven files, and the size and the canonical path of one of them.
#   sh verify/cpp/slack/tests/digest_controls.sh WORKDIR      (after sh verify/cpp/slack/build.sh; WORKDIR must not exist)
set -u
HERE=$(cd "$(dirname "$0")/.." && pwd)
PKG=$(cd "$HERE/../../.." && pwd)
WORK=${1:?usage: digest_controls.sh WORKDIR}
[ ! -e "$WORK" ] || { echo "$WORK exists" >&2; exit 2; }
[ -x "$HERE/bin/check_d4_slack" ] || { echo "build check_d4_slack first" >&2; exit 2; }
mkdir -p "$WORK/X/verify" || exit 2
cp -R "$PKG/verify/graph" "$WORK/X/verify/graph" || exit 2
M=$(cd "$WORK/X" && find verify/graph -name MANIFEST.json -path '*coordinator-replay-2/checks/*')
[ "$(echo "$M" | wc -l | tr -d ' ')" = 1 ] || { echo "expected one MANIFEST.json" >&2; exit 2; }
MAN=$WORK/X/$M
cp "$MAN" "$WORK/MANIFEST.orig"
fail=0
n=0
# edit LINE SEDEXPR: apply one sed command to one line of the manifest
edit() { sed "$1$2" "$WORK/MANIFEST.orig" > "$MAN"; }
flip_first_digit() {  # flip_first_digit LINE: change the first hex digit of the 64-digit value on that line
  c=$(sed -n "$1p" "$WORK/MANIFEST.orig" | sed 's/.*"\([0-9a-f]\)[0-9a-f]\{63\}".*/\1/')
  if [ "$c" = 0 ]; then d=1; else d=0; fi
  edit "$1" "s/\"$c\([0-9a-f]\{63\}\)\"/\"$d\1\"/"
}
control() {  # control LABEL NAME: run the checker on the damaged manifest; it must exit nonzero and name the file
  n=$((n + 1))
  "$HERE/bin/check_d4_slack" --stage residuals --out "$WORK/out$n" > "$WORK/out$n.stdout" 2> "$WORK/out$n.stderr"
  code=$?
  if [ "$code" != 0 ] && grep -q "canonical input changed since the sealed replay: $2" "$WORK/out$n.stderr"; then
    echo "PASS  rejected: $1"
  else
    echo "FAIL  not rejected as required: $1 (exit $code)"; fail=1
  fi
}
for name in verify/assemble.py verify/order_stat/verify_order_stat.py verify/truncated_cell/verify_typed.py verify/truncated_cell/counts.py \
            verify/truncated_cell/exact.py verify/truncated_cell/geom.py verify/truncated_cell/bern.py; do
  line=$(grep -n "\"$name\": {" "$WORK/MANIFEST.orig" | cut -d: -f1)
  [ -n "$line" ] || { echo "$name not in the manifest" >&2; exit 2; }
  flip_first_digit $((line + 3))
  D4_PKG_ROOT="$WORK/X" control "changed recorded SHA-256 of $name" "$name"
  if [ "$name" = verify/assemble.py ]; then
    cp "$WORK/MANIFEST.orig" "$MAN"; edit $((line + 2)) 's/: \([0-9]*\),/: \10,/'
    D4_PKG_ROOT="$WORK/X" control "changed recorded size of $name" "$name"
    cp "$WORK/MANIFEST.orig" "$MAN"; edit $((line + 1)) 's/package\/verify/package\/verifx/'
    D4_PKG_ROOT="$WORK/X" control "changed recorded path of $name" "$name"
  fi
  cp "$WORK/MANIFEST.orig" "$MAN"
done
echo "controls run: $n"
[ "$n" = 9 ] && [ "$fail" = 0 ]
