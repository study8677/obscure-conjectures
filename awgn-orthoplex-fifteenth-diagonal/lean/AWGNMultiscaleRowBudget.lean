import AWGNNearIdentity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le finSum_add finSum_nonneg finSum_scale)

noncomputable def weightedMagnitude {m : Nat} (N : Fin m→R) (x : Fin m→R) : R :=
  finSum (fun j=>N j*realAbs (x j))

theorem weighted_magnitude_nonneg {m : Nat} (N x : Fin m→R) (hN : ∀ i,0≤N i) :
    0≤weightedMagnitude N x := by
  apply finSum_nonneg
  intro i
  exact AwgnFieldToolkit.mul_nonneg (hN i) (realAbs_bounds (x i)).1

/-- A row-profile inequality with arbitrary weights, no ratios between them. -/
theorem multiscale_block_row_absorption {m : Nat} (N z q : Fin m→R) (c : R)
    (hN : ∀ i,0≤N i) (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hrow : ∀ i, realAbs (z i)≤q i+c*N i*weightedMagnitude N z) :
    weightedMagnitude N z≤2*finSum (fun i=>N i*q i) := by
  let M := weightedMagnitude N z
  have H0 : 0≤M := weighted_magnitude_nonneg N z hN
  have H : M≤finSum (fun i=>N i*(q i+c*N i*M)) := by
    apply finSum_le
    intro i
    exact AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hrow i) (hN i)
  have E : (fun i=>N i*(q i+c*N i*M))=
      (fun i=>N i*q i+(c*M)*(N i*N i)) := by
    funext i
    grind
  rw [E,finSum_add,finSum_scale] at H
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hsmall H0
  change M≤_
  grind

theorem multiscale_abs_of_box (x C : R) (h : -C≤x ∧ x≤C) : realAbs x≤C := by
  unfold realAbs
  split <;> grind

theorem abs_sum_of_caps {m : Nat} (p q : Fin m→R) (h : ∀ i,realAbs (p i)≤q i) :
    realAbs (finSum p)≤finSum q := by
  apply multiscale_abs_of_box
  constructor
  · have H : finSum (fun i=> (-1:R)*q i)≤finSum p := by
      apply finSum_le
      intro i
      have I := h i
      have J := (realAbs_bounds (p i)).2.1
      grind
    rw [finSum_scale] at H
    grind
  · apply finSum_le
    intro i
    exact AwgnFieldToolkit.le_trans (realAbs_bounds (p i)).2.2 (h i)

theorem abs_product_of_caps (a b A B : R) (ha : realAbs a≤A) (hb : realAbs b≤B) :
    realAbs (a*b)≤A*B := by
  have J := realAbs_bounds a
  have K := realAbs_bounds b
  exact multiscale_abs_of_box _ _ (real_mul_cap a b A B ⟨by grind,by grind⟩ ⟨by grind,by grind⟩)

/-- A restricted solve can supply its own rank-profile row bound. -/
theorem multiscale_restricted_solve_absorption {m : Nat} (N z b : Fin m→R)
    (H : Fin m→Fin m→R) (c : R)
    (hN : ∀ i,0≤N i)
    (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hH : ∀ i j,realAbs (H i j)≤c*N i*N j)
    (eq : ∀ i,z i=b i+finSum (fun j=>H i j*z j)) :
    weightedMagnitude N z≤2*weightedMagnitude N b := by
  apply multiscale_block_row_absorption N z (fun i=>realAbs (b i)) c hN hsmall
  intro i
  have I : realAbs (finSum (fun j=>H i j*z j))≤c*N i*weightedMagnitude N z := by
    have Q := abs_sum_of_caps (fun j=>H i j*z j) (fun j=> (c*N i)*(N j*realAbs (z j)))
      (fun j=>by
        have U := abs_product_of_caps (H i j) (z j) (c*N i*N j) (realAbs (z j))
          (hH i j) AwgnFieldToolkit.le_refl
        have E : (c*N i*N j)*realAbs (z j)=(c*N i)*(N j*realAbs (z j)) := by grind
        rwa [E] at U)
    rw [finSum_scale] at Q
    exact Q
  have L := realAbs_bounds (finSum (fun j=>H i j*z j))
  have M := realAbs_bounds (b i)
  apply multiscale_abs_of_box
  rw [eq i]
  constructor <;> grind

/-- Rank-profile preservation by a small perturbation solve. -/
theorem multiscale_solve_preserves_profile {m : Nat}
    (N z b : Fin m→R) (H : Fin m→Fin m→R) (c h : R)
    (hc : 0≤c) (hh : 0≤h) (hN : ∀ i,0≤N i)
    (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hH : ∀ i j,realAbs (H i j)≤c*N i*N j)
    (hb : ∀ i,realAbs (b i)≤h*N i)
    (eq : ∀ i,z i=b i+finSum (fun j=>H i j*z j)) :
    ∀ i,realAbs (z i)≤2*h*N i := by
  let S := finSum (fun i=>N i*N i)
  have W := multiscale_restricted_solve_absorption N z b H c hN hsmall hH eq
  have B : weightedMagnitude N b≤h*S := by
    unfold weightedMagnitude S
    rw [←finSum_scale]
    apply finSum_le
    intro i
    have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hb i) (hN i)
    have E : N i*(h*N i)=h*(N i*N i) := by grind
    rwa [E] at K
  have M : weightedMagnitude N z≤2*h*S := by grind
  intro i
  have row : realAbs (finSum (fun j=>H i j*z j))≤c*N i*weightedMagnitude N z := by
    have Q := abs_sum_of_caps (fun j=>H i j*z j) (fun j=>(c*N i)*(N j*realAbs (z j)))
      (fun j=>by
        have U := abs_product_of_caps (H i j) (z j) (c*N i*N j) (realAbs (z j))
          (hH i j) AwgnFieldToolkit.le_refl
        have E : (c*N i*N j)*realAbs (z j)=(c*N i)*(N j*realAbs (z j)) := by grind
        rwa [E] at U)
    rw [finSum_scale] at Q
    exact Q
  have Hc := AwgnFieldToolkit.mul_nonneg hc (hN i)
  have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left M Hc
  have Y := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hsmall
    (AwgnFieldToolkit.mul_nonneg (show 0≤2*h by grind) (hN i))
  change c*S≤1/2 at hsmall
  have Q : c*N i*weightedMagnitude N z≤h*N i := by
    change (c*S)*(2*h*N i)≤(1/2)*(2*h*N i) at Y
    grind
  have W₀ := realAbs_bounds (b i)
  have W₁ := realAbs_bounds (finSum (fun j=>H i j*z j))
  apply multiscale_abs_of_box
  rw [eq i]
  constructor <;> grind

/-- Entrywise inverse control from column equations; no equal-scale assumption. -/
theorem inverse_identity_weighted_profile {m : Nat} (N : Fin m→R)
    (H Ginv : Fin m→Fin m→R) (c : R)
    (hc : 0≤c) (hN : ∀ i,0≤N i)
    (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hH : ∀ i j,realAbs (H i j)≤c*N i*N j)
    (eq : ∀ i j,Ginv i j=(if i=j then 1 else 0)+finSum (fun k=>H i k*Ginv k j)) :
    ∀ i j,realAbs (Ginv i j-(if i=j then 1 else 0))≤2*c*N i*N j := by
  intro i j
  let z := fun a=>Ginv a j-(if a=j then 1 else 0)
  let b := fun a=>H a j
  have eqz (a : Fin m) : z a=b a+finSum (fun k=>H a k*z k) := by
    have F : (fun k=>H a k*Ginv k j)=(fun k=>H a k*z k+(if k=j then H a j else 0)) := by
      funext k
      by_cases e : k=j
      · subst k
        dsimp [z]
        simp <;> grind
      · simp [z,e] <;> grind
    have E := eq a j
    rw [F,finSum_add,AwgnFieldProjection.finSum_single] at E
    dsimp [z,b]
    grind
  have hp := multiscale_solve_preserves_profile N z b H c (c*N j)
    hc (AwgnFieldToolkit.mul_nonneg hc (hN j)) hN hsmall hH
    (fun a=>by
      have J := hH a j
      dsimp [b]
      have O : c*N a*N j=(c*N j)*N a := by grind
      rwa [O] at J) eqz i
  change realAbs (z i)≤_
  have O : 2*(c*N j)*N i=2*c*N i*N j := by grind
  rwa [O] at hp

/-- Replacement of the weighted residual by its source pair budget. -/
theorem weighted_source_cross_slack {n m : Nat}
    (α : Fin n→R) (β N E : Fin m→R) (D : Fin n→Fin m→R) (L : R)
    (hE : ∀ j,0≤E j) (hN : ∀ j,N j≤L*β j)
    (hdef : ∀ j,E j=finSum (fun i=>α i*D i j)) :
    finSum (fun j=>N j*E j)≤L*finSum (fun i=>finSum (fun j=>α i*(β j*D i j))) := by
  have X : finSum (fun j=>N j*E j)≤finSum (fun j=>(L*β j)*E j) := by
    apply finSum_le
    intro j
    exact AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hN j) (hE j)
  have Y : (fun j=>(L*β j)*E j)=(fun j=>L*(β j*E j)) := by
    funext j
    grind
  rw [Y,finSum_scale] at X
  have Z : finSum (fun j=>β j*E j)=finSum (fun i=>finSum (fun j=>α i*(β j*D i j))) := by
    have Q : (fun j=>β j*E j)=(fun j=>finSum (fun i=>α i*(β j*D i j))) := by
      funext j
      rw [hdef j,←finSum_scale]
      congr
      funext i
      grind
    rw [Q,AwgnFieldProjection.finSum_swap]
  rwa [Z] at X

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
