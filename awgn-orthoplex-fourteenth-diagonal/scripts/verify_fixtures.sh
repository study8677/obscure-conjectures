#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd certificates; sha256sum -c SHA256SUMS)
for item in budget upper final_labels; do
  diff -u "certificates/$item.txt" <(python3 "scripts/check_$item.py")
done
python3 scripts/verify_saturated_guard_routes.py
echo 'PASS: exact fixture replays'
