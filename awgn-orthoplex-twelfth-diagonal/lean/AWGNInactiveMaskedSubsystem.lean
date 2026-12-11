import AWGNInactiveOwnerNormalizedCharge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 1800000 in
/-- Solve only the inactive rows without rebuilding or renumbering the
physical frame. The active/free coefficients are held fixed. -/
theorem inactive_masked_subsystem_charge {n : Nat}
    (inactive : Fin n→Bool) (b rhs x : Fin n→R) (E : Fin n→Fin n→R)
    (T U δ : R) (T0 : 0≤T) (U0 : 0≤U) (δ0 : 0≤δ) (δ1 : δ≤1/2)
    (bp : ∀ i,0<b i)
    (force : ∀ i,inactive i=true→b i*realAbs (rhs i)≤T)
    (outside : ∀ i j,inactive i=true→inactive j=false→b i*realAbs (E i j*x j)≤U)
    (small : ∀ i,inactive i=true→
      finSum (fun j=>if inactive j then realAbs (E i j)*(1/b j) else 0)≤δ*(1/b i))
    (eq : ∀ i,x i=rhs i+finSum (fun j=>E i j*x j)) :
    ∀ i,inactive i=true→b i*realAbs (x i)≤2*(T+(n:R)*U) := by
  let E' := fun i j=>if inactive i && inactive j then E i j else (0:R)
  let x' := fun i=>if inactive i then x i else (0:R)
  let extra := fun i j=>if inactive j then (0:R) else E i j*x j
  let f := fun i=>if inactive i then rhs i+finSum (extra i) else (0:R)
  have zeroAbs : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  have aux i (I : inactive i=true) : b i*realAbs (finSum (extra i))≤(n:R)*U := by
    have H := abs_sum_of_caps (fun j=>b i*extra i j) (fun _=>U) (fun j=>by
      cases J:inactive j
      · simpa only [extra,J,Bool.false_eq_true,ite_false,site_abs_mul_nonnegative _ _ (le_of_lt (bp i))]
          using outside i j I J
      · simp only [extra,J,ite_true,AwgnFieldToolkit.mul_zero,zeroAbs]
        exact U0)
    rw [finSum_const_real,AwgnFieldProjection.finSum_scale,site_abs_mul_nonnegative _ _ (le_of_lt (bp i))] at H
    exact H
  have tri (a b : R) : realAbs (a+b)≤realAbs a+realAbs b := by
    have H := realAbs_bounds a
    have J := realAbs_bounds b
    unfold realAbs
    split <;> grind only
  have F i : b i*realAbs (f i)≤T+(n:R)*U := by
    cases I:inactive i
    · simp only [f,I,Bool.false_eq_true,ite_false,zeroAbs,AwgnFieldToolkit.mul_zero]
      have h:=mul_nonneg (nat_real_nonnegative n) U0
      grind only
    · have A:=force i I
      have B:=aux i I
      have C:=mul_le_mul_of_nonneg_left (tri (rhs i) (finSum (extra i))) (le_of_lt (bp i))
      simp only [f,I,ite_true]
      exact le_trans C (by grind only)
  have sm i : finSum (fun j=>realAbs (E' i j)*(1/b j))≤δ*(1/b i) := by
    cases I:inactive i
    · simp only [E',I,Bool.false_and,Bool.false_eq_true,ite_false,zeroAbs,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
      exact mul_nonneg δ0 (le_of_lt (inverse_positive_of_positive _ (bp i)))
    · have X : (fun j=>realAbs (E' i j)*(1/b j))=
          (fun j=>if inactive j then realAbs (E i j)*(1/b j) else 0) := by
        funext j
        cases J:inactive j <;>
         simp only [E',I,J,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,zeroAbs,AwgnFieldToolkit.zero_mul]
      rw [X];exact small i I
  have sys i : x' i=f i+finSum (fun j=>E' i j*x' j) := by
    cases I:inactive i
    · simp only [x',f,E',I,Bool.false_and,Bool.false_eq_true,ite_false,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    · have X : (fun j=>E i j*x j)=(fun j=>extra i j+E' i j*x' j) := by
        funext j;cases J:inactive j <;>
          simp only [extra,E',x',I,J,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,AwgnFieldToolkit.zero_mul,
            AwgnFieldToolkit.add_zero,AwgnFieldToolkit.zero_add]
      have H := eq i
      rw [X,AwgnFieldProjection.finSum_add] at H
      simp only [x',f,I,ite_true]
      exact H.trans (by grind only)
  intro i I
  have H := inactive_owner_subsystem_charge b f x' E' (T+(n:R)*U) δ bp F δ1 sm sys i
  simpa only [x',I,ite_true] using H

private theorem inverse_profile_coarse_gram_entry (b c s Q E : R)
    (bp : 0<b) (cp : 0<c) (H : realAbs E≤(Q*(s*s))*(1/b)*(1/c)) :
    realAbs E*(1/c)/(1/b)≤Q*((s/c)*(s/c)) := by
  let x := 1/b
  let y := 1/c
  have xp : 0<x := inverse_positive_of_positive _ bp
  have yp : 0<y := inverse_positive_of_positive _ cp
  have d := div_mul_cancel (a:=realAbs E*y) (show x≠0 by grind only)
  have e := div_mul_cancel (a:=s) (show c≠0 by grind only)
  have z := div_mul_cancel (a:=1) (show c≠0 by grind only)
  change realAbs E≤Q*(s*s)*x*y at H
  have U := mul_le_mul_of_nonneg_right H (le_of_lt yp)
  have I : s/c=s*y := by
    have P := congrArg (fun a:R=>a*y) e
    grind only
  rw [I]
  apply positive_scale_le_cancel xp
  grind only

/-- Coarse Gram bounds become small on the inverse-profile gauge of
the inactive block, without a sharp deficit estimate within that block. -/
theorem inactive_inverse_profile_gram_small {n : Nat}
    (E : Nat→Fin n→Fin n→R) (b : Nat→Fin n→R) (s : Nat→R) (Q : R)
    (bp : ∀ t i,0<b t i) (Q0 : 0≤Q) (s0 : ∀ t,0≤s t) (ql : ∀ i,RealConverges (fun t=>s t/b t i) 0)
    (coarse : ∀ t i j,realAbs (E t i j)≤(Q*(s t*s t))*(1/b t i)*(1/b t j))
    (inactive : Fin n→Bool) :
    ∃ J : Nat,∀ t,J≤t→∀ i,inactive i=true→
      finSum (fun j=>if inactive j then realAbs (E t i j)*(1/b t j) else 0)≤(1/2:R)*(1/b t i) := by
  let q := fun t i=>Q*((s t/b t i)*(s t/b t i))
  have lim i : RealConverges (fun t=>q t i) 0 := by
    have L := limit_mul _ _ _ _ (ql i) (ql i)
    rw [AwgnFieldToolkit.zero_mul] at L
    exact dual_scale_const_limit _ _ L
  let vmax := fun t=>finSum (q t)
  have vl : RealConverges vmax 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum q (fun _=>0) lim
  obtain ⟨J,HJ⟩ := vl (1/2) (by grind only)
  refine ⟨J,fun t ht i _=>?_⟩
  have per j : (if inactive j then realAbs (E t i j)*(1/b t j) else 0)≤(1/b t i)*q t j := by
    have P := inverse_positive_of_positive _ (bp t i)
    cases inactive j
    · simp only [Bool.false_eq_true,ite_false]
      have Qj : 0≤s t/b t j := by
        have H := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ (bp t j)))
        grind only
      exact mul_nonneg (le_of_lt P) (mul_nonneg Q0 (mul_nonneg Qj Qj))
    · simp only [ite_true]
      have D := inverse_profile_coarse_gram_entry _ _ _ _ _ (bp t i) (bp t j) (coarse t i j)
      have P' := mul_le_mul_of_nonneg_left D (le_of_lt P)
      have I := div_mul_cancel (a:=realAbs (E t i j)*(1/b t j)) (show (1/b t i)≠0 by grind only)
      dsimp only [q]
      grind only
  have B := AwgnFieldProjection.finSum_le _ _ per
  rw [AwgnFieldProjection.finSum_scale] at B
  have C := mul_le_mul_of_nonneg_left (le_of_lt (HJ t ht).1) (le_of_lt (inverse_positive_of_positive _ (bp t i)))
  exact le_trans B (by dsimp only [vmax] at C;grind only)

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
