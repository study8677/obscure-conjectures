#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B scripts/verify_eleventh_rank_reduction.py | diff - certificates/eleventh_rank_certificate.json
python3 -B scripts/verify_eleventh_upper.py | diff - certificates/eleventh_upper_certificate.txt
python3 -B scripts/verify_last_two_support_routes.py | diff - certificates/last_two_support_routes_certificate.json
python3 -B scripts/verify_last_secondary_triple.py | diff - certificates/last_secondary_triple_certificate.json
python3 -B scripts/verify_two_history_retune.py | diff - certificates/two_history_retune_certificate.json
sha256sum -c certificates/SHA256SUMS
