#!/usr/bin/env sh
set -eu
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
root="$here"
cert="$(dirname -- "$here")/certificates"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT HUP INT TERM
for v in activation_ledger guard_support harmonic_pivots cross_row_budget relative_scores weighted_frame_bridge frame_limits moving_retune guarded_simplex inherited_capacity physical_merge stage_state actual_projection original_affine moving_normal stage_transitions absorption_ledger absorption_pivots numeric_history projection_tail terminal_pair_lift reachable_history; do
    c="$(printf '%s' "$v" | tr _ -)"
    python3 "$here/check_$v.py" > "$t/$c.json"
    cmp "$t/$c.json" "$cert/$c.json"
done
python3 "$root/check_outer_dispatch.py"
python3 "$root/check_extremal_geometries.py" > "$t/extremal.json"
cmp "$t/extremal.json" "$cert/extremal-geometries.json"
python3 "$root/check_upper_d21_legacy.py" > "$t/upper.txt"
cmp "$t/upper.txt" "$cert/upper-d21-replay.txt"
python3 "$root/check_upper_intermediate.py" > "$t/upper-intermediate.txt"
cmp "$t/upper-intermediate.txt" "$cert/upper_intermediate_replay.txt"
printf '%s\n' 'PASS: twenty-six finite replay scripts; no geometric move existence or asymptotic theorem is checked.'
