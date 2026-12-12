#!/usr/bin/env bash
# Compile all source modules without Mathlib; run the recursive audit and independent finite checks.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean=${1:-lean}
"$lean" --version | grep -q 'version 4\.36\.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH=$out
for p in Crossing RightRecords FiberProduct InversionGrowth InversionRecords PromotionMask ZeroOrder InversionRecordCount InversionFibers InversionLabels InversionStep InversionHistory CallanGrowth CallanInverse CallanRightPath CallanScore CallanLeftMarks CallanTheta ThetaLocal ThetaInverseCode CallanPermutationCode CallanThreshold ThetaCaseThree TreeRecovery ThetaValidity ThetaExpansion ThetaInduction ThetaScoreGlobal ThetaParent ThetaLeaves ThetaLeftInverse ThetaBijection RankCode RankLifts PermutationFacts PermutationAscent CrossingMinimum PsiLocal PermutationMinima PsiStatistics PsiForward SortedLifts PsiInverse PsiReverseFoundations PsiRebuild PsiSurjection SwitchWords SwitchCommute SwitchReplay SwitchFinish SwitchSemantics SwitchTarget SwitchTargetExact SwitchTargetUnique SwitchSource SwitchSourceExact SwitchFiber RightRecordSplit AttachWeights AttachMarks ForestDistribution InductionInputs EmptyRight InductionDecompose InductionTransfer InductionSummands JointDistribution OriginalConjecture; do
    "$lean" -DwarningAsError=true -o "$out/$p.olean" "$p.lean"
done
"$lean" -DwarningAsError=true Audit.lean
python3 scripts/switch_identity.py 12 8
if [[ "${CHECK_13:-0}" == 1 ]]; then
    "${CXX:-c++}" -O3 -std=c++20 scripts/refined_sets.cpp -o "$out/refined-sets"
    "$out/refined-sets" 1 13
fi
