import AWGNOneRegularReserveMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 5200000 in
theorem regular_singleton_free_from_gauge_lower
    (s z g N P u : Nat→R) (L : R)
    (sp : ∀ t,0<s t) (zp : ∀ t,0<z t) (_gp : ∀ t,0<g t)
    (Np : ∀ t,0<N t) (uP : ∀ t,0<u t) (_Lp : 0<L)
    (can : ∀ t,z t*P t=1) (lo : ∀ t,z t≤L*g t*u t)
    (rz : RealConverges (fun t=>s t/z t) 0) (mass : RealConverges (fun t=>s t*N t*g t) 0) :
    RealConverges (fun t=>s t*s t*s t*P t/(u t/N t)) 0 := by
  have Q := limit_mul _ _ _ _ (limit_mul _ _ _ _ rz rz) mass
  simp only [AwgnFieldToolkit.zero_mul] at Q
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ L Q)
  · intro t
    have z N0 : 0≤P N0 := by
      have H := can N0
      have T := inverse_positive_of_positive _ (zp N0)
      have D := div_mul_cancel (a:=1) (show z N0≠0 by have P:=zp N0;grind only)
      have E := congrArg (fun x:R=>x*(1/z N0)) H
      grind only
    have A := le_of_lt (sp t)
    exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg (mul_nonneg A A) A) (z t))
      (dual_positive_quantities_nonzero _ _ (uP t) (Np t)).2.2.2
  · intro t
    let S := s t/z t
    have S0 : 0≤S := frame_div_nonnegative _ _ (le_of_lt (sp t)) (zp t)
    have vp := (dual_positive_quantities_nonzero _ _ (uP t) (Np t)).2.2.2
    have D := div_mul_cancel (a:=s t*s t*s t*P t) (show u t/N t≠0 by grind only)
    have U := div_mul_cancel (a:=u t) (show N t≠0 by have H:=Np t;grind only)
    have Z := div_mul_cancel (a:=s t) (show z t≠0 by have H:=zp t;grind only)
    change S*z t=s t at Z
    have M := mul_le_mul_of_nonneg_left (lo t) (mul_nonneg (mul_nonneg S0 S0) (le_of_lt (sp t)))
    have H := can t
    have X : (S*S*s t)*z t=s t*s t*s t*P t := by
      have L := congrArg (fun u:R=>u*(S*S*s t*z t)) H
      grind only
    change s t*s t*s t*P t/(u t/N t)≤L*(S*S*(s t*N t*g t))
    apply positive_scale_le_cancel vp
    grind only

theorem regular_calibration_positive_lower_bound
    (q u z : Nat→R) (value : R) (qp : ∀ t,0<q t) (up : ∀ t,0<u t) (zp : ∀ t,0<z t)
    (vp : 0<value) (cal : RealConverges (fun t=>q t*u t/z t) value) :
    ∃ C:R,0<C ∧ ∀ t,z t≤C*q t*u t := by
  obtain ⟨lo,hi,lp,hp,l,h⟩ := nested_gauge_calibration_from_ratio (fun t=>q t*u t) z value
    (fun t=>mul_pos (qp t) (up t)) zp vp cal
  have p := inverse_positive_of_positive _ lp
  refine ⟨1/lo,p,fun t=>?_⟩
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (l t) (le_of_lt p)
  have E := div_mul_cancel (a:=1) (show lo≠0 by grind only)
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
