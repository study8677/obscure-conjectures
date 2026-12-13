#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd certificates && sha256sum -c SHA256SUMS)
python3 -B scripts/check_profiles.py
python3 -B scripts/check_upper_d17.py
for stem in small_height_profiles sole_coarse_frontier plane_pair_roles rank6_labels; do
 python3 -B "scripts/check_${stem}.py" --verify "certificates/${stem}.json"
done
