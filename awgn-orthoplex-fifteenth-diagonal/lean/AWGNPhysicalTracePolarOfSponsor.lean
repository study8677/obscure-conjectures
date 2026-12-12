import AWGNPhysicalCompactTraceSponsor
import AWGNStableGroupsAfterPositiveCircuitSponsorsSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)

theorem PhysicalCompactTrace.polarOfDisjointCompactSponsor {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {τ : Nat→Nat} {α : Nat→Fin a→R} {u : R} {x : Fin d→R}
    (P : PhysicalCompactTrace fr A E W0 ω v τ α u x)
    (_ap : ∀ t i,0≤α t i) (_am : ∀ t,finSum (α t)=1)
    (sp : ∀ t,0<s t) (D : Fin d→R)
    (sponsor : HistoricalGuardSponsor (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (fun j=> -D j))
    (dis : ∀ i j,sponsor.atoms i≠A j) :
    dot D x≤0 := by
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (α t)
  let V := fun t=>coordinates (fun j=>Z (τ t) (sponsor.atoms j)) (sponsor.coeff t)
  let p := fun t=>orthogonalResidual (fun j=>W (τ t) (P.block.p j)) (P.block.hp t) (U t)
  let q := fun t=>orthogonalResidual (fun j=>W (τ t) (sponsor.budget.p j)) (sponsor.budget.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>p t) 0
  have rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p t) (q t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A sponsor.atoms sponsor.goodAtoms dis
      α sponsor.coeff sponsor.coeffNonneg sponsor.mass P.block sponsor.budget
  have lim : ∀ j,RealConverges (fun t=>sponsor.scale t*q t j) (sponsor.radius*D j) := by
    intro j
    have e : -(sponsor.radius*(-D j))=sponsor.radius*D j := by grind only
    rw [←e]
    exact sponsor.rayLimit j
  have pol := normalized_relative_pair_score_nonpositive _ p q w sponsor.scale K u 0
    x (fun j=>sponsor.radius*D j) rel
    (fun _=>le_of_lt (compact_weight_positive _ _)) sponsor.scaleNonneg P.limW sponsor.vanishes
    (by rw [AwgnFieldToolkit.mul_zero]) P.limV lim
  rw [dot_scale_right_real] at pol
  have p0 : sponsor.radius * dot x D≤sponsor.radius*0 := by rwa [AwgnFieldToolkit.mul_zero]
  have out := positive_scale_le_cancel sponsor.radiusPos p0
  rwa [AwgnFieldProjection.dot_comm]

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
