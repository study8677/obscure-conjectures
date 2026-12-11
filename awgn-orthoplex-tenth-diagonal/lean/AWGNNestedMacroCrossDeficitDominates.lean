import AWGNNestedCrossGaugeVanish
import AWGNDualFiniteReceiverBounds
import AWGNWeightedPairSiteSlack
import AWGNVirtualOwnerScaledDeficits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 1500000 in
/-- A nonnegative deficit for one macroscopic edge controls every
cross-group atom deficit at the correct finer gauges. -/
theorem nested_macro_atom_normalized_cross_bound {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (Θ : Nat→Fin a→R) (β : Nat→Fin b→R) (κ u : Nat→R) (K L : R)
    (Θ0 : ∀ t i,0≤Θ t i) (β0 : ∀ t i,0≤β t i)
    (Θ1 : ∀ t,finSum (Θ t)=1) (β1 : ∀ t,finSum (β t)=1)
    (κ0 : ∀ t,0≤κ t) (u0 : ∀ t,0≤u t)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (H : RealConverges (fun t=>κ t*u t*(K-dot (coordinates (A t) (Θ t)) (coordinates (B t) (β t)))) L) :
    ∃ C:R,0<C ∧ ∀ t i j,
      (κ t*Θ t i)*(u t*β t j)*(K-dot (A t i) (B t j))≤C := by
  obtain ⟨C,Cp,CC⟩ := dual_global_positive_bound_of_convergence _ _ H
  refine ⟨C,Cp,fun t i j=>?_⟩
  have D := weighted_centroid_deficit_dominates_individual (A t) (B t) (Θ t) (β t) K
    (Θ0 t) (β0 t) (Θ1 t) (β1 t) (cap t)
  have M := mul_le_mul_of_nonneg_left (D.2 i j) (mul_nonneg (κ0 t) (u0 t))
  have CA := CC t
  have Z := realAbs_bounds (κ t*u t*(K-dot (coordinates (A t) (Θ t)) (coordinates (B t) (β t))))
  exact le_trans (by grind only : (κ t*Θ t i)*(u t*β t j)*(K-dot (A t i) (B t j))≤
    κ t*u t*(K-dot (coordinates (A t) (Θ t)) (coordinates (B t) (β t)))) (by grind only)

/-- The M–B relative score estimate gives the compact deficit limit
without a rate comparison between the two moving scales. -/
theorem nested_fine_macro_deficit_limit {d : Nat}
    (M B P Q : Nat→Fin d→R) (κ u : Nat→R) (K : R) (x y : Fin d→R)
    (κ0 : ∀ t,0≤κ t) (u0 : ∀ t,0≤u t)
    (κL : RealConverges κ 0) (uL : RealConverges u 0)
    (xL : ∀ j,RealConverges (fun t=>κ t*P t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>u t*Q t j) (y j))
    (E : RelativeScoreTail (fun t=>dot (M t) (B t)) (fun t=>dot (P t) (Q t)) K) :
    RealConverges (fun t=>κ t*u t*(K-dot (M t) (B t))) (-(dot x y)) := by
  have H := relative_normalized_dot_deficit_limit _ _ _ _ _ _ _ _ _ _ E κ0 u0 κL uL xL yL
  rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at H
  simpa only [show (0:R)-dot x y= -(dot x y) by grind only] using H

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
