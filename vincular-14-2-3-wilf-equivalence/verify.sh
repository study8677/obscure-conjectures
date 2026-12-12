#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean=${1:-lean}
"$lean" --version | grep 'version 4\.36\.0,'
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|Lean\.ofReduceBool|^[[:space:]]*axiom[[:space:]]' ./*.lean; then
  echo "Forbidden Lean construct" >&2
  exit 1
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
for module in Frontier ActiveCompositions CutSymmetry ProjectedGrowth TruncationDynamics SeedBoundary NoLossParents NoLossWeights CutCoordinates TwoCutTransfer DefectOneTransfer DefectOneWeights DefectOne CutConservation ConservationRows SuffixGrowth SuffixConservation DeflateGrowth TerminalThird DeflateResidual BoundedSuffix FinalSymmetry LiteralVincular ActiveLabelA ActiveLabelB OriginalWilf; do
  "$lean" -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
done
"$lean" -DwarningAsError=true Audit.lean
python3 scripts/deflate_terminal.py
python3 scripts/cut_symmetry.py "${CUT_DEPTH:-14}"
python3 scripts/terminal_scan.py 10 8
python3 scripts/crosscheck_counts.py
