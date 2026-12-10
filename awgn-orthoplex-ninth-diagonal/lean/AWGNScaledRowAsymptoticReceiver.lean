import AWGNScaledRowBalancedReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_right)

theorem nonnegative_finSum_term_le {n : Nat} (f : Fin n→R) (p : ∀ i,0≤f i) (i : Fin n) :
    f i≤finSum f := by
  have H := AwgnFieldProjection.finSum_le (fun j=>if j=i then f j else 0) f (fun j=>by
    by_cases h : j=i
    · rw [ite_eq_left h];exact AwgnFieldToolkit.le_refl
    · rw [ite_eq_right h];exact p j)
  rw [AwgnFieldProjection.finSum_single] at H
  exact H

theorem scaled_row_balance_vanishing_receiver {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (M F : Nat→Fin d→R) (ρ : Nat→Fin n→R) (K C D : R)
    (ρp : ∀ t i,0<ρ t i) (C0 : 0≤C) (D0 : 0≤D)
    (small : ∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0)
    (force : ∀ i,RealConverges (fun t=>realAbs (dot (M t) (W t i))/ρ t i) 0)
    (cap : ∀ t,dot (M t) (F t)≤K)
    (receiver : ∀ t,finSum (fun i=>ρ t i*realAbs (dot (W t i) (F t)))≤
      C*(K-dot (M t) (F t))+D)
    (balance : ∀ t,orthogonalResidual (W t) (hW t) (M t)=(fun _=>0)) :
    RealConverges (fun t=>dot (M t) (F t)) 0 := by
  let aij := fun t i j=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i
  let bi := fun t i=>realAbs (dot (M t) (W t i))/ρ t i
  let a := fun t=>finSum (fun i=>finSum (aij t i))
  let b := fun t=>finSum (bi t)
  have aL : RealConverges a 0 := by
    have L := limit_finSum (fun t i=>finSum (aij t i)) (fun _=>0) (fun i=>by
      simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum (fun t=>aij t i) (fun _=>0) (small i))
    simpa only [AwgnFieldProjection.finSum_zero] using L
  have bL : RealConverges b 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum bi (fun _=>0) force
  have part t i j : 0≤aij t i j := by
    have H := mul_nonneg (mul_nonneg (realAbs_bounds (axisDefect (W t) i j)).1 (le_of_lt (ρp t j)))
      (le_of_lt (inverse_positive_of_positive _ (ρp t i)))
    dsimp [aij]
    grind only
  have bi0 t i : 0≤bi t i := by
    have H := mul_nonneg (realAbs_bounds (dot (M t) (W t i))).1
      (le_of_lt (inverse_positive_of_positive _ (ρp t i)))
    dsimp [bi]
    grind only
  have b0 t : 0≤b t := AwgnFieldProjection.finSum_nonneg _ (bi0 t)
  have row t i : finSum (fun j=>realAbs (axisDefect (W t) i j)*ρ t j)≤a t*ρ t i := by
    have H := nonnegative_finSum_term_le (fun i=>finSum (aij t i))
      (fun j=>AwgnFieldProjection.finSum_nonneg _ (part t j)) i
    have E : (fun j=>ρ t i*aij t i j)=(fun j=>realAbs (axisDefect (W t) i j)*ρ t j) := by
      funext j
      have F := AwgnFieldToolkit.div_mul_cancel (a:=realAbs (axisDefect (W t) i j)*ρ t j)
        (show ρ t i≠0 by have P:=ρp t i;grind only)
      dsimp [aij]
      grind only
    rw [←E,finSum_scale]
    have V := mul_le_mul_of_nonneg_right H (le_of_lt (ρp t i))
    dsimp [a]
    grind only
  have rhs t i : realAbs (dot (M t) (W t i))≤b t*ρ t i := by
    have H := nonnegative_finSum_term_le (bi t) (bi0 t) i
    have E := AwgnFieldToolkit.div_mul_cancel (a:=realAbs (dot (M t) (W t i)))
      (show ρ t i≠0 by have P:=ρp t i;grind only)
    have P := mul_le_mul_of_nonneg_right H (le_of_lt (ρp t i))
    dsimp [bi,b] at *
    grind only
  obtain ⟨J,HJ⟩ := aL (1/2) (by grind only)
  have aBound t : a (t+J)≤1/2 := by
    have H:= (HJ (t+J) (by omega)).1
    grind only
  have bl : RealConverges (fun t=>b (t+J)) 0 := convergence_after_common_tail _ _ bL J
  have T := scaled_row_balanced_receiver_limit (fun t=>W (t+J)) (fun t=>hW (t+J))
    (fun t=>M (t+J)) (fun t=>F (t+J)) (fun t=>ρ (t+J)) (fun t=>a (t+J)) (fun t=>b (t+J))
    K C D (fun t=>ρp (t+J)) (fun t=>b0 (t+J)) C0 D0 aBound bl (fun t=>row (t+J)) (fun t=>rhs (t+J))
    (fun t=>cap (t+J)) (fun t=>receiver (t+J)) (fun t=>balance (t+J))
  intro ε ep
  obtain ⟨N,h⟩ := T ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have E : t-J+J=t := by omega
  have X := h (t-J) (by omega)
  dsimp only at X
  rwa [E] at X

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
