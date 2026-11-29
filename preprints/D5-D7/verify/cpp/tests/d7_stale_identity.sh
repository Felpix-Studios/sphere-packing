#!/bin/sh
set -eu
root=$(pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/d7-stale.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/verify/cpp/bin" "$scratch/verify/D5"
cp verify/D5/polynomial_core.cpp "$scratch/verify/D5/"
cp -R verify/cpp/common verify/cpp/D5 verify/cpp/D7 "$scratch/verify/cpp/"
cp verify/cpp/bin/endpoint_d7 "$scratch/verify/cpp/bin/"
reject() {
  code=0
  "$scratch/verify/cpp/bin/endpoint_d7" "$root/data/D7/D7_BONF_z160c_r2.json" "$root/data/D7/receipt-2026-11-27.json" "$scratch/out" > "$scratch/log" 2>&1 || code=$?
  [ "$code" -eq 1 ] && grep -F "$1" "$scratch/log" || { cat "$scratch/log"; exit 1; }
}
reject 'ENDPOINT FAILED: verifier digest'
for source in D5/d5.cpp common/arbx.hpp; do
  printf '\n' >> "$scratch/verify/cpp/$source"
  reject "D7 verifier source changed since build: verify/cpp/$source"
  cp "verify/cpp/$source" "$scratch/verify/cpp/$source"
done
