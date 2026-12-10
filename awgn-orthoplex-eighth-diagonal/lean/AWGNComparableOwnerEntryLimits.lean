import AWGNScaledOwnerEntryLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 1600000 in
theorem scaled_owner_entry_compare_weights_bound
    (s u v a b E : R) (sp : 0<s) (up : 0<u) (vp : 0<v) (ap : 0<a) (bp : 0<b)
    (alo : a≤2*u) (bhi : v≤2*b) :
    realAbs E*(v/s)/(u/s)≤4*(realAbs E*(b/s)/(a/s)) := by
  have U := (dual_positive_quantities_nonzero _ _ up sp).2.2.2
  have A := (dual_positive_quantities_nonzero _ _ ap sp).2.2.2
  have B := (dual_positive_quantities_nonzero _ _ bp sp).2.2.2
  have Ue := div_mul_cancel (a:=u) (show s≠0 by grind only)
  have Ve := div_mul_cancel (a:=v) (show s≠0 by grind only)
  have Ae := div_mul_cancel (a:=a) (show s≠0 by grind only)
  have Be := div_mul_cancel (a:=b) (show s≠0 by grind only)
  have H := div_mul_cancel (a:=realAbs E*(v/s)) (show u/s≠0 by grind only)
  have J := div_mul_cancel (a:=realAbs E*(b/s)) (show a/s≠0 by grind only)
  have eq1 : (realAbs E*(v/s)/(u/s))*u=realAbs E*v := by
    calc
      _ = ((realAbs E*(v/s)/(u/s))*(u/s))*s := by rw [←Ue];grind only
      _ = _ := by rw [H];grind only
  have eq2 : (realAbs E*(b/s)/(a/s))*a=realAbs E*b := by
    calc
      _ = ((realAbs E*(b/s)/(a/s))*(a/s))*s := by rw [←Ae];grind only
      _ = _ := by rw [J];grind only
  have P := mul_le_mul_of_nonneg_right alo (mul_nonneg (realAbs_bounds E).1 (le_of_lt vp))
  have Q := mul_le_mul_of_nonneg_right bhi (mul_nonneg (realAbs_bounds E).1 (le_of_lt up))
  apply positive_scale_le_cancel (mul_pos up ap)
  calc
    _ = ((realAbs E*(v/s)/(u/s))*u)*a := by grind only
    _ = realAbs E*v*a := by rw [eq1]
    _ ≤ 2*(realAbs E*u*v) := by grind only
    _ ≤ 4*(realAbs E*b*u) := by grind only
    _ = _ := by rw [←eq2];grind only

theorem scaled_owner_entry_compare_weights
    (s u v a b E : Nat→R)
    (sp : ∀ t,0<s t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t) (ap : ∀ t,0<a t) (bp : ∀ t,0<b t)
    (alo : ∀ t,a t≤2*u t) (bhi : ∀ t,v t≤2*b t)
    (L : RealConverges (fun t=>realAbs (E t)*(b t/s t)/(a t/s t)) 0) :
    RealConverges (fun t=>realAbs (E t)*(v t/s t)/(u t/s t)) 0 := by
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ 4 L)
  · intro t
    have X := (dual_positive_quantities_nonzero _ _ (up t) (sp t)).2.2.2
    have Y := (dual_positive_quantities_nonzero _ _ (vp t) (sp t)).2.2.2
    have V := mul_nonneg (mul_nonneg (realAbs_bounds (E t)).1 (le_of_lt Y))
      (le_of_lt (inverse_positive_of_positive _ X))
    grind only
  · intro t
    exact scaled_owner_entry_compare_weights_bound _ _ _ _ _ _ (sp t) (up t) (vp t) (ap t) (bp t) (alo t) (bhi t)

theorem scaled_owner_to_free_compare_weights
    (s u a E : Nat→R) (sp : ∀ t,0<s t) (up : ∀ t,0<u t) (ap : ∀ t,0<a t)
    (alo : ∀ t,a t≤2*u t)
    (L : RealConverges (fun t=>realAbs (E t)/(a t/s t)) 0) :
    RealConverges (fun t=>realAbs (E t)/(u t/s t)) 0 := by
  have S : RealConverges (fun t=>realAbs (E t)*((s t)/(s t))/(a t/s t)) 0 := by
    have H t : s t/s t=1 := by
      have A := div_mul_cancel (a:=s t) (show s t≠0 by have H:=sp t;grind only)
      have B := div_mul_cancel (a:=1) (show s t≠0 by have H:=sp t;grind only)
      grind only
    simpa only [H,Lean.Grind.Semiring.mul_one] using L
  simpa only [show ∀ t,s t/s t=1 by
    intro t
    have A := div_mul_cancel (a:=s t) (show s t≠0 by have H:=sp t;grind only)
    have B := div_mul_cancel (a:=1) (show s t≠0 by have H:=sp t;grind only)
    grind only,Lean.Grind.Semiring.mul_one] using
      scaled_owner_entry_compare_weights s u s a s E sp up sp ap sp alo
        (fun t=>by have H:=sp t;grind only) S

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
