#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for script in check_large_shapes.py check_stereographic_upper.py check_two_pair_singleton_route.py check_divergent_pair_singleton.py verify_seventh_regular_frame.py; do
  python3 -B "$script"
done
