import AWGNWeightedSiteProfileLimits
import AWGNProjectionVanishing
import AWGNUpperPairBounds
import AWGNTriangleSingletonNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (div_mul_cancel le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_right)

private theorem abs_nonnegative (a : R) : 0≤realAbs a := by
  have H:=realAbs_bounds a
  grind only

theorem small_raw_shift_both_inverse_rates (q r u v c S : R)
    (up : 0<u) (vp : 0<v) (cp : 0<c) (a : c≤u*q) (b : c≤ -(v*r)) :
    let D := q-r
    let δ := -(S/D)
    0<D ∧ S+δ*D=0 ∧ realAbs (δ/u)≤realAbs S/c ∧ realAbs (δ/v)≤realAbs S/c := by
  intro D δ
  have qp : 0<q := by
    apply Classical.byContradiction
    intro T
    have H := mul_nonneg (le_of_lt up) (show 0≤ -q by grind only)
    grind only
  have rn : r<0 := by
    apply Classical.byContradiction
    intro T
    have H := mul_nonneg (le_of_lt vp) (show 0≤r by grind only)
    grind only
  have dp : 0<D := by dsimp [D];grind only
  have h : δ*D= -S := by
    have F := div_mul_cancel (a:=S) (show D≠0 by grind only)
    dsimp [δ]
    grind only
  have P (x : R) (xp : 0<x) (hx : c≤x*D) : realAbs (δ/x)≤realAbs S/c := by
    have dx := div_mul_cancel (a:=δ) (show x≠0 by grind only)
    have dc := div_mul_cancel (a:=realAbs S) (show c≠0 by grind only)
    have A : x*D*realAbs (δ/x)=realAbs S := by
      rw [←site_abs_mul_nonnegative _ _ (le_of_lt (mul_pos xp dp))]
      have e : x*D*(δ/x)= -S := by grind only
      rw [e]
      unfold realAbs
      split <;> split <;> grind only
    apply divide_comparison_positive c _ _ cp
    have M := mul_le_mul_of_nonneg_right hx (abs_nonnegative (δ/x))
    grind only
  refine ⟨dp,by grind only,P u up ?_,P v vp ?_⟩
  · have H := mul_nonneg (le_of_lt up) (show 0≤ -r by grind only)
    dsimp [D]
    grind only
  · have H := mul_nonneg (le_of_lt vp) (le_of_lt qp)
    dsimp [D]
    grind only

theorem limit_from_real_abs_zero (f : Nat→R) (h : RealConverges (fun t=>realAbs (f t)) 0) :
    RealConverges f 0 := by
  intro ε e
  obtain ⟨N,H⟩ := h ε e
  refine ⟨N,fun t nt=>?_⟩
  have A := H t nt
  have B := realAbs_bounds (f t)
  constructor <;> grind only

set_option maxHeartbeats 1600000 in
/-- Without comparing the two inverse scales, an exact cancellation
changes the raw pair by a vector tending to zero. -/
theorem retune_moving_pair_with_normalized_opposition {d : Nat}
    (X Y E : Nat→Fin d→R) (x y e : Fin d→R)
    (u v S : Nat→R) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (xL : ∀ j,RealConverges (fun t=>u t*X t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>v t*Y t j) (y j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (pos : 0<dot e x) (neg : dot e y<0) (SL : RealConverges S 0) :
    ∃ J : Nat,∃ δ : Nat→R,
      RealConverges (fun t=>δ t/u (t+J)) 0 ∧ RealConverges (fun t=>δ t/v (t+J)) 0 ∧
      (∀ t,S (t+J)+δ t*(dot (E (t+J)) (X (t+J))-dot (E (t+J)) (Y (t+J)))=0) ∧
      ∀ j,RealConverges (fun t=>δ t*(X (t+J) j-Y (t+J) j)) 0 := by
  let a := dot e x
  let b := -(dot e y)
  let c := (a*b)/(2*(a+b))
  have bp : 0<b := by dsimp [b];grind only
  have Dp : 0<2*(a+b) := by dsimp [a];grind only
  have h : c*(2*(a+b))=a*b := div_mul_cancel (by grind only)
  have cp : 0<c := by
    dsimp [c]
    exact (dual_positive_quantities_nonzero _ _ (mul_pos pos bp) Dp).2.2.2
  have ap : 0<a-c := by
    have A := mul_pos (show 0<a by exact pos) (show 0<2*a+b by grind only)
    apply Classical.byContradiction
    intro N
    have B := mul_nonneg (le_of_lt Dp) (show 0≤c-a by grind only)
    grind only
  have bpp : 0<b-c := by
    have A := mul_pos bp (show 0<a+2*b by grind only)
    apply Classical.byContradiction
    intro N
    have B := mul_nonneg (le_of_lt Dp) (show 0≤c-b by grind only)
    grind only
  have f := limit_dot _ _ _ _ eL xL
  have g := limit_dot _ _ _ _ eL yL
  let q := fun t=>dot (E t) (X t)
  let r := fun t=>dot (E t) (Y t)
  have f' : RealConverges (fun t=>u t*q t) a := by simpa only [dot_scale_right_real,q,a] using f
  have g' : RealConverges (fun t=> -(v t*r t)) b := by
    have H : RealConverges (fun t=>v t*r t) (dot e y) := by simpa only [dot_scale_right_real,r] using g
    exact limit_neg _ _ H
  obtain ⟨I,A⟩ := f' (a-c) ap
  obtain ⟨K,B⟩ := g' (b-c) bpp
  let J := I+K
  let δ := fun t=> -(S (t+J)/(q (t+J)-r (t+J)))
  have bound t := small_raw_shift_both_inverse_rates (q (t+J)) (r (t+J)) (u (t+J)) (v (t+J)) c (S (t+J))
    (up _) (vp _) cp (by have H:=A (t+J) (by dsimp [J];omega);grind only)
    (by have H:=B (t+J) (by dsimp [J];omega);grind only)
  have cc : RealConverges (fun t=>realAbs (S (t+J))/c) 0 := by
    have H := limit_mul _ _ _ _ (realAbs_limit_zero _ (convergence_after_common_tail _ _ SL J)) (limit_const (1/c))
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : (fun t=>realAbs (S (t+J))*(1/c))=(fun t=>realAbs (S (t+J))/c) := by
      funext t
      grind only
    rwa [E] at H
  have α : RealConverges (fun t=>δ t/u (t+J)) 0 :=
    limit_from_real_abs_zero _ (nonnegative_squeeze_zero _ _ cc (fun _=>abs_nonnegative _) (fun t=>(bound t).2.2.1))
  have β : RealConverges (fun t=>δ t/v (t+J)) 0 :=
    limit_from_real_abs_zero _ (nonnegative_squeeze_zero _ _ cc (fun _=>abs_nonnegative _) (fun t=>(bound t).2.2.2))
  refine ⟨J,δ,α,β,fun t=>(bound t).2.1,fun j=>?_⟩
  have P := limit_mul _ _ _ _ α (convergence_after_common_tail _ _ (xL j) J)
  have Q := limit_mul _ _ _ _ β (convergence_after_common_tail _ _ (yL j) J)
  rw [AwgnFieldToolkit.zero_mul] at P Q
  have H := limit_sub _ _ _ _ P Q
  have E' : (fun t=>δ t/u (t+J)*(u (t+J)*X (t+J) j)-δ t/v (t+J)*(v (t+J)*Y (t+J) j))=
      (fun t=>δ t*(X (t+J) j-Y (t+J) j)) := by
    funext t
    have F := div_mul_cancel (a:=δ t) (show u (t+J)≠0 by have A:=up (t+J);grind only)
    have G := div_mul_cancel (a:=δ t) (show v (t+J)≠0 by have A:=vp (t+J);grind only)
    grind only
  rwa [E',show (0:R)-0=0 by grind only] at H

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
