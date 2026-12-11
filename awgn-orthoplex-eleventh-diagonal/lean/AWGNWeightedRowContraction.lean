import AWGNMultiscaleRowBudget
import AWGNMultiscaleDeficitLimits
import AWGNSecondBalanceWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Relative weighted diagonal dominance; no common rate or rank-one
entry envelope is required. -/
theorem weighted_row_contraction_solve {n : Nat}
    (w b x : Fin n→R) (E : Fin n→Fin n→R) (δ T : R)
    (w0 : ∀ i,0<w i) (hb : ∀ i,realAbs (b i)≤T*w i)
    (δ1 : δ≤1/2)
    (small : ∀ i,finSum (fun j=>realAbs (E i j)*w j)≤δ*w i)
    (eq : ∀ i,x i=b i+finSum (fun j=>E i j*x j)) :
    ∀ i,realAbs (x i)≤2*T*w i := by
  intro i
  obtain ⟨k,hk⟩ := AwgnFieldProjection.finite_min (fun i=> -(realAbs (x i)/w i)) i
  let M := realAbs (x k)/w k
  have wN i : 0≤w i := AwgnFieldToolkit.le_of_lt (w0 i)
  have M0 : 0≤M := by
    have H := mul_nonneg (realAbs_bounds (x k)).1 (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (w0 k)))
    dsimp [M]
    grind only
  have id i : (realAbs (x i)/w i)*w i=realAbs (x i) :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=w0 i;grind only)
  have C i : realAbs (x i)≤M*w i := by
    have H := hk i
    have J : realAbs (x i)/w i≤M := by dsimp [M];grind only
    have X := mul_le_mul_of_nonneg_right J (wN i)
    rwa [id] at X
  have Der : realAbs (finSum (fun j=>E k j*x j))≤M*(δ*w k) := by
    have L := abs_sum_of_caps (fun j=>E k j*x j) (fun j=>M*(realAbs (E k j)*w j)) (fun j=>by
      have H := abs_product_of_caps (E k j) (x j) (realAbs (E k j)) (M*w j)
        AwgnFieldToolkit.le_refl (C j)
      grind only)
    rw [finSum_scale] at L
    exact le_trans L (mul_le_mul_of_nonneg_left (small k) M0)
  have absBound : realAbs (x k)≤T*w k+M*(δ*w k) := by
    rw [eq]
    have H := realAbs_bounds (b k)
    have J := realAbs_bounds (finSum (fun j=>E k j*x j))
    have K := hb k
    unfold realAbs
    split <;> grind only
  have e : M*w k=realAbs (x k) := id k
  have upper : M≤2*T := by
    have K := mul_le_mul_of_nonneg_right δ1 (mul_nonneg M0 (wN k))
    by_cases L : M≤2*T
    · exact L
    · have Z := AwgnFieldToolkit.mul_pos (show 0<M-2*T by grind only) (w0 k)
      grind only
  exact le_trans (C i) (mul_le_mul_of_nonneg_right upper (wN i))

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
