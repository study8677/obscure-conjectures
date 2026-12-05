#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for c in even even-cp odd-mixed odd-equal; do
 python3 -I verify.py verify "certificates/$c.json" "$c" | diff - "certificates/$c.out"
done
