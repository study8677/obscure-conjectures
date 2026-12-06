#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for k in 41-42 45-46-a8; do
 c++ -O3 -std=c++17 "scripts/$k/roots.cpp" -o "$t/roots"
 "$t/roots" >"$t/components"
 grep -v '^COMP ' "$t/components" |diff - "certificates/$k/star-counts.txt"
 python3 -B "scripts/$k/verify.py" "$t/components" "certificates/$k/cert.jsonl.gz" |diff - "certificates/$k/checks.txt"
done
echo '123 independent exact separating forms verified.'
