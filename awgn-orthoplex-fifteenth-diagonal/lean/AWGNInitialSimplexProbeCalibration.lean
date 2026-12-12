import AWGNPhysicalCenteredSimplexPacketFive
import AWGNCenteredSimplexCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

set_option maxHeartbeats 7000000 in
theorem CenteredSimplexPhysicalRates.initial_tail_probe_calibration {m n a h d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {v : CentroidBlock m→Fin d→R} {pk : SimplexCompactCovering W W0 Z o good A s K S v id}
    (P : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pk)
    (pick : Fin h→Fin a) :
    let Y := fun t i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))
    ∃ D : Nat→Fin h→Fin a→R,
      (∀ t i,finSum (D t i)=0) ∧
      (∀ i j,RealConverges (fun t=>coordinates (Y t) (D t i) j) (v (A (pick i)) j)) ∧
      (∀ i j,RealConverges (fun t=>D t i j/(P.w t*pk.α t j)) 0) := by
  classical
  intro Y
  let I := fun t j=>compactSiteWeight (fun _ : Fin 1=>Z t (A j)) 0
  let h := fun i j=>if j=pick i then (1:R) else 0
  let D := fun t i=>simplexCenterWeight (pk.α t) (fun j=>h i j*I t j)
  have YL := simplex_center_columns_keep_heavy_limits Y pk.α I P.w (fun j=>v (A j)) pk.val
    P.wp P.coarse P.rawScaledL P.macroL
  refine ⟨D,fun t i=>simplex_center_weight_has_zero_sum _ _ (pk.am t),?_,?_⟩
  · intro i j
    have V t := congrFun (simplex_center_coordinate_identity (Y t) (pk.α t) (I t) (h i)) j
    have choose {X : Fin a→Fin d→R} : coordinates X (h i) j=X (pick i) j := by
      change finSum (fun k=>h i k*X k j)=_
      have e : (fun k=>h i k*X k j)=(fun k=>if k=pick i then X k j else 0) := by
        funext k
        by_cases q : k=pick i
        · simp only [h,q,ite_true,Lean.Grind.Semiring.one_mul]
        · simp only [h,q,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    have E : (fun t=>coordinates (Y t) (D t i) j)=(fun t=>simplexCenterColumns (Y t) (pk.α t) (I t) (pick i) j) :=
      funext (fun t=>(V t).trans choose)
    rw [E]
    exact YL (pick i) j
  · intro i
    exact simplex_center_weight_ratio_tends_zero pk.α I (fun _=>h i) P.w (h i) pk.ap P.wp
      P.coarse P.fine (fun j=>limit_const (h i j))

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
