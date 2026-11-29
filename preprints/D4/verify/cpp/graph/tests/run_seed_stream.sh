#!/bin/sh
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
BIN=$HERE/bin/d4graph
REAL_SOLVER=$(command -v cadical)
REAL_CHECKER=${DRAT_TRIM:-$(command -v drat-trim)}
export REAL_SOLVER REAL_CHECKER
WORK=$(mktemp -d "${TMPDIR:-/tmp}/seed-test.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
export WORK
mkdir "$WORK/bin" "$WORK/tmp"
TMPDIR=$WORK/tmp
export TMPDIR
DRAT_TRIM=$REAL_CHECKER "$BIN" step21 9,2,13 > "$WORK/log"
grep -q '"proof_transport": "validated binary DRAT stream"' "$WORK/log"
grep -q '"status": "D4_SEED_RECHECK_PASS", "claims": 1' "$WORK/log"

cat > "$WORK/bin/cadical" <<'SOLVER'
#!/bin/sh
set -u
[ "$2" = --binary ] && [ -p "$4" ] || exit 99
echo "$$" > "$WORK/producer.pid"
case "$MODE" in
  before-open) exit 7;;
  early-checker|checker-signal) exec sleep 30;;
  truncated-real)
    exec 3>"$4"
    "$REAL_SOLVER" "$@"; code=$?
    printf 'd\202' >&3
    exit "$code";;
  malformed) printf '%b' "$BYTES" > "$4";;
  false-proof) printf 'a\000' > "$4";;
esac
echo 's UNSATISFIABLE'
exit 20
SOLVER
cat > "$WORK/bin/checker" <<'CHECKER'
#!/bin/sh
if [ "$2" != -i ]; then exec "$REAL_CHECKER" "$@"; fi
[ "$#" = 4 ] && [ "$3" = -t ] || exit 99
case "$MODE" in
  early-checker|checker-signal)
    while [ ! -s "$WORK/producer.pid" ]; do sleep 0.01; done
    if [ "$MODE" = checker-signal ]; then kill -TERM "$$"; fi;;
  false-proof) exec "$REAL_CHECKER" "$@";;
  *) cat >/dev/null;;
esac
echo 's VERIFIED'
CHECKER
chmod +x "$WORK/bin/cadical" "$WORK/bin/checker"
PATH=$WORK/bin:$PATH DRAT_TRIM=$WORK/bin/checker
export PATH DRAT_TRIM MODE BYTES
reject() {
    MODE=$1; BYTES=${3:-}; rm -f "$WORK/producer.pid"
    if "$BIN" step21 9,2,13 > "$WORK/log" 2>&1; then echo "unexpected pass: $MODE" >&2; exit 1; fi
    grep -q "$2" "$WORK/log" || { cat "$WORK/log" >&2; exit 1; }
    if grep -q 'D4_SEED_RECHECK_PASS' "$WORK/log" || kill -0 "$(cat "$WORK/producer.pid")" 2>/dev/null; then exit 1; fi
    [ -z "$(ls -A "$TMPDIR")" ] || exit 1
}
reject before-open 'seed solver failed'
reject truncated-real 'incomplete binary DRAT'
reject false-proof 'seed DRAT checker failed'
reject malformed 'record prefix' 'a\000x'
reject malformed 'invalid binary DRAT literal' 'a\001\000a\000'
reject malformed 'overlong or overflowing' 'a\202\000\000a\000'
reject malformed 'overlong or overflowing' 'a\200\200\200\200\010\000a\000'
reject malformed 'missing empty addition' 'a\002\000d\000'
reject malformed 'incomplete binary DRAT' 'a\000d\002'
reject early-checker 'before proof EOF'
reject checker-signal 'seed DRAT checker failed'
echo GRAPH_SEED_STREAM_CONTROLS_PASS
