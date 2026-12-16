#!/bin/sh
# Full source check, kernel replay and comparison of theorem statements.
set -eu
CDPATH= cd -- "$(dirname -- "$0")/.."
python=${PYTHON:-python3}
case ${1:-build} in
    build|resume|verify|sources) mode=${1:-build} ;;
    *) echo 'Usage: scripts/check.sh [sources|build|resume|verify]' >&2; exit 2 ;;
esac
[ "$#" -le 1 ] || { echo 'Expected at most one argument.' >&2; exit 2; }

"$python" -I -B scripts/check.py sources
[ "$mode" != sources ] || exit 0

build=../d4-kernel-build
cross=../d4-cross
if [ "$mode" = build ] && { [ -e "$build" ] || [ -e "$cross" ]; }; then
    echo 'The build needs fresh output directories. See docs/VERIFYING.md.' >&2
    exit 1
fi
if [ "${D4_USE_LEAN_PATH:-0}" = 1 ]; then
    : "${LEAN_PATH:?Set LEAN_PATH to the trusted external libraries.}"
else
    lake exe cache get
    LEAN_PATH="$(lake env printenv LEAN_PATH)"
    export LEAN_PATH
fi
if [ "$mode" != verify ]; then
    "$python" -I -B scripts/check.py "$mode" "$build"
fi
"$python" -I -B scripts/check.py verify "$build"
if [ "$mode" != verify ]; then
    "$python" -I -B scripts/type-audit/cross.py run "$build" "$cross"
fi
"$python" -I -B scripts/type-audit/cross.py verify "$build" "$cross"
