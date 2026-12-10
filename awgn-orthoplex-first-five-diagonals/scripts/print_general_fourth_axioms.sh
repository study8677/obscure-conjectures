#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean_bin="${LEAN_BIN:-lean}"
olean_dir="${1:-$PWD}"
f=$(mktemp --suffix=.lean)
trap 'rm -f -- "$f"' EXIT
cat > "$f" <<'LEAN'
import AWGNGeneralBoundedFourthDiagonal
#print axioms AwgnCompletion.PlanarAux.planar_finite_dichotomy
#print axioms AwgnCompletion.PlanarAux.planar_general_select
#print axioms AwgnCompletion.general_fourth_convergent_scaled_midpoints
#print axioms AwgnCompletion.general_fourth_bounded_scaled_midpoints
LEAN
LEAN_PATH="$olean_dir" "$lean_bin" -DwarningAsError=true "$f"
