import AWGNNestedVirtualWeightedEntries
import AWGNScaledRowProjectionCoefficientTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2600000 in
theorem masked_owner_coefficients_from_virtual_entries {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (o : Fin n→Option (Fin a)) (s : Nat→R)
    (θ η : Nat→Fin a→R) (sp : ∀ t,0<s t) (tp : ∀ t i,0<θ t i)
    (η0 : ∀ t i,0≤η t i) (le : ∀ t i,η t i≤θ t i) :
    let ρ := mixedOwnerRadius o s θ
    let U := fun t=>coordinates (Z t) (η t)
    (∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0) →
    (∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0) →
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hw (t+J)) (U (t+J)) i)≤e t*ρ (t+J) i := by
  intro ρ U gram src
  have p t i : 0<ρ t i := by
    cases O:o i with
    | none => simp only [ρ,mixedOwnerRadius,O];grind only
    | some j =>
      simpa only [ρ,mixedOwnerRadius,O] using (dual_positive_quantities_nonzero _ _ (tp t j) (sp t)).2.2.2
  have F i j : RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*η t i/ρ t j) 0 := by
    apply scaled_bound_limit_zero _ _ (src i j)
    · intro t
      exact frame_div_nonnegative _ _ (mul_nonneg (realAbs_bounds _).1 (η0 t i)) (p t j)
    · intro t
      have H := mul_le_mul_of_nonneg_left (le t i) (realAbs_bounds (dot (W t j) (Z t i))).1
      have L := mul_le_mul_of_nonneg_right H (le_of_lt (inverse_positive_of_positive _ (p t j)))
      grind only
  exact scaled_row_projection_coefficient_tail W hw U ρ p gram (weighted_raw_forcing_from_entry_limits W Z η ρ η0 p F)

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
