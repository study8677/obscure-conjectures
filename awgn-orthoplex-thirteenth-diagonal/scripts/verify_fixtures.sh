#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd certificates; sha256sum -c SHA256SUMS)
for fixture in budget upper triple_projection_obstruction residual_census; do
 diff -u "certificates/$fixture.txt" <(python3 "scripts/check_$fixture.py")
done
echo 'PASS: exact fixture replays'
