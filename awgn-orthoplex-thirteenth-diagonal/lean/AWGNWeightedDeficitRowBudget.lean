import AWGNSecondNormalizedUnionTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

noncomputable def zeroSelfDeficit {a d : Nat} (X : Fin a→Fin d→R) (K : R) (i j : Fin a) : R :=
  if i=j then 0 else K-dot (X i) (X j)

noncomputable def weightedDeficitCost {a d : Nat} (X : Fin a→Fin d→R) (γ : Fin a→R) (s K : R) : R :=
  finSum (fun i=>finSum (fun j=>s*s*zeroSelfDeficit X K i j*γ j/γ i))

theorem zeroSelfDeficit_nonnegative {a d : Nat} (X : Fin a→Fin d→R) (K : R)
    (cap : ∀ i j,i≠j→dot (X i) (X j)≤K) (i j : Fin a) :
    0≤zeroSelfDeficit X K i j := by
  unfold zeroSelfDeficit
  split
  · exact AwgnFieldToolkit.le_refl
  · rename_i ne
    have L := cap i j ne
    grind only

/-- Any collection of disjoint source groups admits weighted row
contraction as soon as each ordered cross-deficit rate vanishes.
Same-owner physical Gram and centroid-row terms are exactly zero. -/
theorem physical_weighted_deficit_row_budget {n a d : Nat}
    (W : Fin n→Fin d→R) (X : Fin a→Fin d→R) (ρ : Fin n→Fin a)
    (γ : Fin a→R) (s K G S : R) (s0 : 0≤s) (G0 : 0≤G) (S0 : 0≤S)
    (γ0 : ∀ i,0<γ i)
    (cap : ∀ i j,i≠j→dot (X i) (X j)≤K)
    (gram : ∀ i j,realAbs (axisDefect W i j)≤G*(s*s)*zeroSelfDeficit X K (ρ i) (ρ j))
    (row : ∀ i j,realAbs (dot (W i) (X j))≤S*s*zeroSelfDeficit X K (ρ i) j) :
    let E := weightedDeficitCost X γ s K
    0≤E ∧
    (∀ i,finSum (fun j=>realAbs (axisDefect W i j)*γ (ρ j))≤(G*(n:R)*E)*γ (ρ i)) ∧
    (∀ i,s*realAbs (dot (W i) (coordinates X γ))≤(S*(a:R)*E)*γ (ρ i)) := by
  intro E
  let c := fun i j=>s*s*zeroSelfDeficit X K i j*γ j/γ i
  have cMul i j : c i j*γ i=s*s*zeroSelfDeficit X K i j*γ j :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=γ0 i;grind only)
  have c0 i j : 0≤c i j := by
    have Z := mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (zeroSelfDeficit_nonnegative X K cap i j)) (le_of_lt (γ0 j))
    by_cases h : 0≤c i j
    · exact h
    · have N := mul_pos (show 0< -(c i j) by grind only) (γ0 i)
      have D := cMul i j
      grind only
  have ep : 0≤E := AwgnFieldProjection.finSum_nonneg _ (fun i=>AwgnFieldProjection.finSum_nonneg _ (c0 i))
  have cB i j : c i j≤E := le_trans (finite_sum_entry_le _ (c0 i) j)
    (finite_sum_entry_le (fun i=>finSum (c i)) (fun i=>AwgnFieldProjection.finSum_nonneg _ (c0 i)) i)
  refine ⟨ep,?_,?_⟩
  · intro i
    have B j : realAbs (axisDefect W i j)*γ (ρ j)≤G*E*γ (ρ i) := by
      have H := mul_le_mul_of_nonneg_right (gram i j) (le_of_lt (γ0 (ρ j)))
      have Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cB (ρ i) (ρ j)) G0) (le_of_lt (γ0 (ρ i)))
      have eq : G*(s*s)*zeroSelfDeficit X K (ρ i) (ρ j)*γ (ρ j)=G*(c (ρ i) (ρ j)*γ (ρ i)) := by
        rw [cMul]
        grind only
      rw [eq,←Lean.Grind.Semiring.mul_assoc] at H
      exact le_trans H Q
    have H := AwgnFieldProjection.finSum_le _ _ B
    rw [finSum_const_real] at H
    grind only
  · intro i
    rw [dot_coordinates]
    have bound := abs_sum_of_caps (fun j=>γ j*dot (W i) (X j)) (fun j=>realAbs (γ j*dot (W i) (X j))) (fun _=>AwgnFieldToolkit.le_refl)
    have A : (fun j=>realAbs (γ j*dot (W i) (X j)))=(fun j=>γ j*realAbs (dot (W i) (X j))) := by
      funext j
      rw [site_abs_mul_nonnegative _ _ (le_of_lt (γ0 j))]
    rw [A] at bound
    have B j : s*(γ j*realAbs (dot (W i) (X j)))≤S*E*γ (ρ i) := by
      have Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cB (ρ i) j) S0) (le_of_lt (γ0 (ρ i)))
      calc
        _≤(S*s*zeroSelfDeficit X K (ρ i) j)*(s*γ j) := by
          have eq : s*(γ j*realAbs (dot (W i) (X j)))=realAbs (dot (W i) (X j))*(s*γ j) := by grind only
          rw [eq]
          exact mul_le_mul_of_nonneg_right (row i j) (mul_nonneg s0 (le_of_lt (γ0 j)))
        _=S*(c (ρ i) j*γ (ρ i)) := by rw [cMul];grind only
        _≤_ := by rw [←Lean.Grind.Semiring.mul_assoc];exact Q
    have H := AwgnFieldProjection.finSum_le _ _ B
    rw [finSum_scale,finSum_const_real] at H
    have P := mul_le_mul_of_nonneg_left bound s0
    grind only

theorem weightedDeficitCost_limit {a d : Nat} (X : Nat→Fin a→Fin d→R)
    (γ : Nat→Fin a→R) (s : Nat→R) (K : R)
    (H : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (X t) K i j*γ t j/γ t i) 0) :
    RealConverges (fun t=>weightedDeficitCost (X t) (γ t) (s t) K) 0 := by
  have H1 i := limit_finSum _ (fun _=>0) (H i)
  have I : ∀ i,RealConverges
    (fun t=>finSum (fun j=>s t*s t*zeroSelfDeficit (X t) K i j*γ t j/γ t i)) 0 := by
    intro i
    have B := H1 i
    rwa [AwgnFieldProjection.finSum_zero] at B
  have B := limit_finSum _ (fun _=>0) I
  rwa [AwgnFieldProjection.finSum_zero] at B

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
