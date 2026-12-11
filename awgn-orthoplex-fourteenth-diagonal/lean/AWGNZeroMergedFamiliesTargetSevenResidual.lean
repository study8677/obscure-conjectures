import AWGNZeroMergedBlocksTargetEdges
import AWGNPairCoveringSynchronizationUniversalResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def PairCoveringCompactOnUniversalResidual.toZeroMergedSevenResidual {m n : Nat}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+7)→R}
    (pb : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v id)
    (sp : ∀ t,0<s t) (wp : 0<pb.weight) (vz : ∀ j,pb.val j=0) :
    ZeroMergedBlockCrossPacket W Z o good s K S A pb.α := by
  let b := fun t=>s t*pb.b t
  let c := fun t=>s t*s t*pb.coef t
  refine ⟨pb.r,pb.p,pb.loc,pb.po,pb.h,?_,pb.e,b,c,pb.e0,?_,?_,pb.eL,?_,pb.coefL,pb.ext,pb.axis,?_⟩
  · intro j
    have H := recovery_limit_when_weight_positive _ _ _ _ wp pb.weightL (pb.valL j)
    have E : pb.val j/pb.weight=0 := by rw [vz];grind only
    simpa only [E,id] using H
  · exact fun t=>mul_nonneg (le_of_lt (sp t)) (pb.b0 t)
  · exact fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (pb.coef0 t)
  · have e t : b t/s t=pb.b t := by
      have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s t≠0 by have H:=sp t;grind only)
      dsimp only [b] at *
      grind only
    simpa only [e] using pb.bL
  · intro t i
    have q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (pb.budget t i) (le_of_lt (sp t))
    dsimp only [c]
    have q' : s t*realAbs (projectionCoefficients (fun i=>W t (pb.p i)) (pb.h t)
        (coordinates (fun i=>Z t (A i)) (pb.α t)) i)≤s t*(s t*pb.coef t*pb.α t (pb.loc i)) := q
    grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
