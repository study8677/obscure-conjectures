#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
pair() {
    python3 "scripts/$1.py" > "$out/$2.txt"
    diff -u "certificates/$2.txt" "$out/$2.txt"
}
pair count_exact count
pair check_direct_corners direct
pair check_even_partition even
pair check_generic_orbit_cardinality generic
pair check_odd_cardinality odd
printf 'PASS: all five independent Python fixture outputs match\n'
