#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
(cd certificates && sha256sum -c SHA256SUMS)
for part in twelfth_upper guard_family_calibration double_history_calibration full_guard_circuit_reduction residual_census; do
  python3 "scripts/verify_${part}.py" > "${TMPDIR:-/tmp}/awgn-twelfth-$part-$$.txt"
  diff -u "certificates/$part.txt" "${TMPDIR:-/tmp}/awgn-twelfth-$part-$$.txt"
  rm "${TMPDIR:-/tmp}/awgn-twelfth-$part-$$.txt"
done
echo 'PASS: five exact Python fixture sets replayed'
