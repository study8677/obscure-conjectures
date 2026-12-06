#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
${CXX:-c++} -std=c++17 -O3 scripts/census.cpp -o "$t/census"
${CXX:-c++} -std=c++17 -O3 scripts/audit.cpp -o "$t/audit"
python3 scripts/gen.py > "$t/slices"
{ "$t/census" < "$t/slices"; "$t/audit" < "$t/slices"; } > "$t/replay"
if [[ ${1:-} == --transcript ]]; then
  cat "$t/replay"
else
  cmp certificates/replay.txt "$t/replay"
  cat "$t/replay"
fi
