import AWGNSecondBalanceProjectionTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_le)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Lifting a nonnegative per-owner weighted average to a row labelled
by that owner is safe even if the particular weight tends to zero. -/
theorem second_weight_ancestor_bound {a : Nat} (α D : Fin a→R) (i : Fin a)
    (α0 : ∀ j,0≤α j) (D0 : ∀ j,0≤D j) :
    α i*D i≤finSum (fun j=>α j*D j) :=
  finite_sum_entry_le (fun j=>α j*D j) (fun _=>mul_nonneg (α0 _) (D0 _)) i

theorem second_weight_repeated_owner_sum {a n : Nat} (α θ D : Fin a→R) (ρ : Fin n→Fin a)
    (C : R) (C0 : 0≤C) (α0 : ∀ j,0≤α j) (D0 : ∀ j,0≤D j)
    (αθ : ∀ j,θ j≤C*α j) :
    finSum (fun i=>θ (ρ i)*D (ρ i))≤(n:R)*C*finSum (fun j=>α j*D j) := by
  let δ := finSum (fun j=>α j*D j)
  have H := finSum_le (fun i=>θ (ρ i)*D (ρ i)) (fun _=>C*δ) (fun i=>by
    have A := mul_le_mul_of_nonneg_right (αθ (ρ i)) (D0 (ρ i))
    have B := mul_le_mul_of_nonneg_left (second_weight_ancestor_bound α D (ρ i) α0 D0) C0
    grind only)
  rw [finSum_const_real] at H
  exact le_trans H (by dsimp [δ];grind only)

/-- Mixed Gram rows for the two grouped sources. After multiplying the
pair-owned row by its old weight, the estimate involves only the actual
macro/singleton deficit, not a coarse bound of the original pair scale. -/
theorem second_balance_cross_row_pair_to_singleton {a n : Nat}
    (α D : Fin a→R) (i : Fin a) (E : Fin n→R)
    (g r : R) (g0 : 0≤g) (r0 : 0≤r)
    (α0 : ∀ j,0≤α j) (D0 : ∀ j,0≤D j)
    (sharp : ∀ j,realAbs (E j)≤g*D i) :
    α i*finSum (fun j=>realAbs (E j)*r)≤
      (n:R)*g*r*finSum (fun j=>α j*D j) := by
  have X := finSum_le (fun j=>realAbs (E j)*r) (fun _=>(g*D i)*r)
    (fun j=>mul_le_mul_of_nonneg_right (sharp j) r0)
  rw [finSum_const_real] at X
  have H := mul_le_mul_of_nonneg_left X (α0 i)
  have Z := mul_le_mul_of_nonneg_left (second_weight_ancestor_bound α D i α0 D0)
    (mul_nonneg (mul_nonneg (nat_real_nonnegative n) g0) r0)
  grind only

theorem second_balance_cross_row_singleton_to_pair {a n : Nat}
    (α θ D : Fin a→R) (ρ : Fin n→Fin a) (E : Fin n→R)
    (g C : R) (g0 : 0≤g) (C0 : 0≤C)
    (α0 : ∀ j,0≤α j) (θ0 : ∀ j,0≤θ j) (D0 : ∀ j,0≤D j)
    (αθ : ∀ j,θ j≤C*α j) (sharp : ∀ j,realAbs (E j)≤g*D (ρ j)) :
    finSum (fun j=>realAbs (E j)*θ (ρ j))≤
      (n:R)*g*C*finSum (fun i=>α i*D i) := by
  have X := finSum_le (fun j=>realAbs (E j)*θ (ρ j)) (fun j=>g*(θ (ρ j)*D (ρ j)))
    (fun j=>by have J:=mul_le_mul_of_nonneg_right (sharp j) (θ0 (ρ j));grind only)
  rw [finSum_scale] at X
  have J := mul_le_mul_of_nonneg_left (second_weight_repeated_owner_sum α θ D ρ C C0 α0 D0 αθ) g0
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
