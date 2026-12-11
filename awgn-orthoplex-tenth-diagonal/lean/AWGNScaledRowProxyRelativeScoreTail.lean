import AWGNScaledRowRelativeScoreTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_right mul_le_mul_of_nonneg_left le_trans)

/-- Use an independently capped atom score, while applying the correction to a partially
projected receiver. This permits exact vanishing of the receiver's inactive owned rows. -/
theorem scaled_row_proxy_relative_score_tail {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (M F : Nat→Fin d→R) (ρ : Nat→Fin n→R) (K C D : R)
    (ρp : ∀ t i,0<ρ t i) (C0 : 0≤C) (D0 : 0≤D)
    (small : ∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0)
    (force : ∀ i,RealConverges (fun t=>realAbs (dot (M t) (W t i))/ρ t i) 0)
    (S e1 e2 : Nat→R) (cap : ∀ t,S t≤K)
    (e10 : ∀ t,0≤e1 t) (e20 : ∀ t,0≤e2 t)
    (e1L : RealConverges e1 0) (e2L : RealConverges e2 0)
    (proxy : ∀ t,realAbs (S t-dot (M t) (F t))≤e1 t*(K-S t)+e2 t)
    (receiver : ∀ t,finSum (fun i=>ρ t i*realAbs (dot (W t i) (F t)))≤
      C*(K-S t)+D) :
    ∃ J : Nat, RelativeScoreTail (fun t=>S (t+J))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hW (t+J)) (M (t+J)))
        (orthogonalResidual (W (t+J)) (hW (t+J)) (F (t+J)))) K := by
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
  have two0 : (0:R)≤2 := by grind only
  let er := fun t=>e1 (t+J)+(2*C)*b (t+J)
  let ea := fun t=>e2 (t+J)+(2*D)*b (t+J)
  have erL := limit_add _ _ _ _ (convergence_after_common_tail _ _ e1L J) (dual_scale_const_limit _ (2*C) bl)
  have eaL := limit_add _ _ _ _ (convergence_after_common_tail _ _ e2L J) (dual_scale_const_limit _ (2*D) bl)
  rw [AwgnFieldToolkit.add_zero] at erL eaL
  refine ⟨J,fun t=>cap (t+J),er,ea,fun t=>?_,fun t=>?_,erL,eaL,fun t=>?_⟩
  · have A:=e10 (t+J);have B:=mul_nonneg (mul_nonneg two0 C0) (b0 (t+J));dsimp only [er];grind only
  · have A:=e20 (t+J);have B:=mul_nonneg (mul_nonneg two0 D0) (b0 (t+J));dsimp only [ea];grind only
  let T := t+J
  let c := projectionCoefficients (W T) (hW T) (M T)
  have coef := weighted_row_contraction_solve (ρ T) (fun i=>dot (M T) (W T i)) c
    (axisDefect (W T)) (a T) (b T) (ρp T) (rhs T) (aBound t) (row T) (projection_as_gram_solve (W T) (hW T) (M T))
  have E : dot (M T) (F T)-dot (orthogonalResidual (W T) (hW T) (M T))
      (orthogonalResidual (W T) (hW T) (F T))=
      finSum (fun j=>c j*dot (W T j) (F T)) := by
    rw [AwgnFieldProjection.dot_comm (M T) (F T),
      AwgnFieldProjection.dot_comm (orthogonalResidual (W T) (hW T) (M T)),
      full_projection_score_owner_sum]
    congr 1
    funext i
    rw [AwgnFieldProjection.dot_comm (F T)]
    change dot (W T i) (F T)*c i=_
    grind only
  let P := dot (orthogonalResidual (W T) (hW T) (M T)) (orthogonalResidual (W T) (hW T) (F T))
  have bd : realAbs (dot (M T) (F T)-P)≤(2*b T)*(C*(K-S T)+D) := by
    dsimp only [P]
    rw [E]
    have B := abs_sum_of_caps (fun i=>c i*dot (W T i) (F T)) (fun i=>(2*b T)*(ρ T i*realAbs (dot (W T i) (F T))))
      (fun i=>by
        have D := abs_product_of_caps (c i) (dot (W T i) (F T)) _ _ (coef i) AwgnFieldToolkit.le_refl
        exact le_trans D (by grind only))
    rw [finSum_scale] at B
    exact le_trans B (mul_le_mul_of_nonneg_left (receiver T) (mul_nonneg two0 (b0 T)))
  have tri (x y : R) : realAbs (x+y)≤realAbs x+realAbs y := by
    have H := realAbs_bounds x
    have K := realAbs_bounds y
    unfold realAbs
    split <;> grind only
  have J := le_trans (tri (S T-dot (M T) (F T)) (dot (M T) (F T)-P))
    (show realAbs (S T-dot (M T) (F T))+realAbs (dot (M T) (F T)-P)≤
      (e1 T*(K-S T)+e2 T)+(2*b T)*(C*(K-S T)+D) by
      have A := proxy T
      grind only)
  change realAbs (S T-P)≤er t*(K-S T)+ea t
  have A : S T-dot (M T) (F T)+(dot (M T) (F T)-P)=S T-P := by grind only
  rw [A] at J
  exact le_trans J (by dsimp only [er,ea,T] at *;grind only)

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
