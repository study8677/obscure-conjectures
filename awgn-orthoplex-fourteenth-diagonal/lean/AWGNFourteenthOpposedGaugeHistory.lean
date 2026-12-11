import AWGNFourteenthLowOpposedHistoricalBlendSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def opposedInitialBlendGaugeHistorySeven {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} (H : FourteenthOpposedInitialBlendSevenResidual B i j P y) : Prop :=
  ∀ u w,u≠w →
    (NestedPairCoarseGauges (fun t=>s (t+H.J)) (fun t=>H.α t u) (fun t=>H.α t w)
      (fun t=>centroidRawProfile (Z (t+H.J) (B.opposedSites i j u)))
      (fun t=>centroidRawProfile (Z (t+H.J) (B.opposedSites i j w)))) ∨
    (NestedDirectedSharpGauges (fun t=>s (t+H.J)) (fun t=>H.α t u) (fun t=>H.α t w)
      (fun t=>K-dot (Z (t+H.J) (B.opposedSites i j u)) (Z (t+H.J) (B.opposedSites i j w))))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
