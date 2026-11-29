#!/bin/sh
# Driver-level run of the ported stage processes of step 26 from a fresh copy of the package outside the project, with a
# stripped environment. Builds in the copy, runs `check_d4_slack --stage NAME --out DIR` for each stage listed (default:
# shared00 contacts residuals graph-anchor), requires exit 0, the PASS lines, and a result.json equal to the shipped replay of the
# Python run (byte for byte), and checks that the copy is unchanged by the runs.
#   sh verify/cpp/slack/tests/run_stages.sh WORKDIR [stage ...]
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
SRC=$(cd "$HERE/../../.." && pwd)
. "$HERE/../buildenv.sh"
WORK=${1:?usage: run_stages.sh WORKDIR [stage ...]}
shift
STAGES=${*:-shared00 contacts residuals graph-anchor}
[ ! -e "$WORK" ] || { echo "$WORK exists" >&2; exit 2; }
mkdir -p "$WORK/out"
PKG=$WORK/pkg
copy_package "$SRC" "$PKG" || exit 2
ENV="env -i HOME=$WORK PATH=${SAFE_PATH:-/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin:/usr/local/bin} CXX=${CXX:-c++} FLINT_PREFIX=${FLINT_PREFIX:-}"
$ENV sh "$PKG/verify/cpp/slack/build.sh" check_d4_slack > "$WORK/out/build.log" 2>&1
tail -1 "$WORK/out/build.log"
PROOF=$PKG/verify/graph/work/completed/2026-11-24-optimization-audit/d4resume/proof
hash_tree() { sha256_tree "$PKG" "$1"; }
hash_tree "$WORK/before.sha256"
pass=0
fail=0
for stage in $STAGES; do
  case $stage in
    shared00) want=$PROOF/source/work/active/g-aa0defb93b9f/d4/cc27-mid/schur/residual-5555/sign-5746/full-review-2/result.json; line='PORTABLE SHARED00 PASS' ;;
    contacts) want=$PROOF/contacts_replay/result.json; line='PORTABLE STAGE PASS contacts' ;;
    residuals) want=$PROOF/residuals_replay_v2/result.json; line='PORTABLE STAGE PASS residuals' ;;
    graph-anchor) want=$PROOF/graph_anchor_replay/result.json; line='PORTABLE STAGE PASS graph-anchor' ;;
    *) echo "unknown stage $stage" >&2; exit 2 ;;
  esac
  set +e
  nice -n 10 $ENV "$PKG/verify/cpp/slack/bin/check_d4_slack" --stage "$stage" --out "$WORK/out/$stage" > "$WORK/out/$stage.stdout" 2> "$WORK/out/$stage.stderr"
  code=$?
  set -e
  if [ $code = 0 ] && grep -qF "$line" "$WORK/out/$stage.stdout" && cmp -s "$WORK/out/$stage/result.json" "$want"; then
    echo "PASS  stage $stage"; pass=$((pass + 1))
  else
    echo "FAIL  stage $stage (exit $code)"; fail=$((fail + 1))
  fi
done
hash_tree "$WORK/after.sha256"
if cmp -s "$WORK/before.sha256" "$WORK/after.sha256"; then echo "PASS  package copy unchanged by the runs ($(wc -l < "$WORK/after.sha256" | tr -d ' ') files)"; else echo "FAIL  package copy changed"; fail=$((fail + 1)); fi
echo "stages passed: $pass, failed: $fail"
[ "$fail" = 0 ]
