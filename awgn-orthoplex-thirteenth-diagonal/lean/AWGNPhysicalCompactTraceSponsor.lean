import AWGNHistoricalAlignedReindexSix
import AWGNPreparedSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem PhysicalCompactTrace.noReturnFromSponsor {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R} {τ : Nat→Nat} {α : Nat→Fin a→R}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {u : R} {x : Fin d→R} (P : PhysicalCompactTrace fr A E W0 ω v τ α u x)
    (sp : ∀ t,0<s t) (D : Fin d→R)
    (sponsor : HistoricalGuardSponsor (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S D)
    (dis : ∀ i j,sponsor.atoms i≠A j) (xp : dot D x≤0) :
    dot D x=0 := by
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (α t)
  let V := fun t=>coordinates (fun j=>Z (τ t) (sponsor.atoms j)) (sponsor.coeff t)
  let p := fun t=>orthogonalResidual (fun j=>W (τ t) (P.block.p j)) (P.block.hp t) (U t)
  let q := fun t=>orthogonalResidual (fun j=>W (τ t) (sponsor.budget.p j)) (sponsor.budget.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>p t) 0
  have rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p t) (q t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A sponsor.atoms sponsor.goodAtoms dis
      α sponsor.coeff sponsor.coeffNonneg sponsor.mass P.block sponsor.budget
  exact consumed_guard_no_return_from_disjoint_sponsor U V p q K w sponsor.scale
    (fun _=>le_of_lt (compact_weight_positive _ _)) sponsor.scaleNonneg u P.limW sponsor.vanishes
    x D sponsor.radius sponsor.radiusPos xp P.limV sponsor.rayLimit rel

theorem PhysicalCompactTrace.orthogonalPositiveCore {m n d a h b : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {τ : Nat→Nat}
    {α : Nat→Fin a→R} {u : R} {x : Fin d→R}
    (P : PhysicalCompactTrace fr A E W0 ω v τ α u x) (B : Fin b→CentroidBlock m) (bg : ∀ i,good (B i))
    (bz : ∀ i,ω (B i)=0) (sep : ∀ i j,B i≠A j)
    (lam : Fin b→R) (pos : ∀ i,0<lam i) (dep : coordinates (fun i=>v (B i)) lam=(fun _=>0)) :
    ∀ i,dot (v (B i)) x=0 :=
  positive_dependency_polar_is_orthogonal (fun i=>v (B i)) lam pos dep x
    (fun i=>P.polar (B i) (bg i) (sep i) (bz i))


end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
