import AWGNHistoricalGuardSponsor
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates)
open AwgnFieldToolkit (le_of_lt)

theorem PreparedBlockCrossBudget.compact_no_return_from_sponsor {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {α : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (sp : ∀ t,0<s t) (D : Fin d→R)
    (sponsor : HistoricalGuardSponsor W Z o good s K S D)
    (dis : ∀ i j,sponsor.atoms i≠A j) (Ω : R) (x : Fin d→R) (xp : dot D x≤0) :
    let U := fun t=>coordinates (fun j=>Z t (A j)) (α t)
    let p := fun t=>orthogonalResidual (fun j=>W t (P.p j)) (P.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>p t) 0
    RealConverges w Ω →
    (∀ j,RealConverges (fun t=>w t*p t j) (x j)) →
    dot D x=0 := by
  intro U p w wL xL
  let V := fun t=>coordinates (fun j=>Z t (sponsor.atoms j)) (sponsor.coeff t)
  let q := fun t=>orthogonalResidual (fun j=>W t (sponsor.budget.p j)) (sponsor.budget.hp t) (V t)
  have rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p t) (q t)) K :=
    two_prepared_blocks_relative_score W Z o good s sp K S A sponsor.atoms sponsor.goodAtoms dis
      α sponsor.coeff sponsor.coeffNonneg sponsor.mass P sponsor.budget
  exact consumed_guard_no_return_from_disjoint_sponsor U V p q K w sponsor.scale
    (fun _=>le_of_lt (compact_weight_positive _ _)) sponsor.scaleNonneg Ω wL sponsor.vanishes
    x D sponsor.radius sponsor.radiusPos xp xL sponsor.rayLimit rel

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
