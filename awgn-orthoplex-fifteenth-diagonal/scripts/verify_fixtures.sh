#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd certificates; sha256sum -c SHA256SUMS)
for item in budget upper rank_shapes; do
  diff -u "certificates/$item.txt" <(python3 "scripts/check_$item.py")
done
echo 'PASS: exact fixture replays'
