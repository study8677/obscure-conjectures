import AWGNMultistageRegularFullActivationLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 4100000 in
theorem regular_prior_lower_after_retune (z g q u v : Nat→R) (C : R)
    (_zp : ∀ t,0<z t) (gp : ∀ t,0<g t) (qp : ∀ t,0<q t)
    (_uP : ∀ t,0<u t) (vP : ∀ t,0<v t) (Cp : 0<C)
    (lo : ∀ t,z t≤C*g t*u t) (uv : ∀ t,u t≤2*v t)
    (ran : RealConverges (fun t=>g t/q t) 0) :
    ∃ C' : R,0<C' ∧ ∀ t,z t≤C'*q t*v t := by
  obtain ⟨M,Mp,bd⟩ := dual_global_positive_bound_of_convergence _ _ ran
  refine ⟨2*C*M,mul_pos (mul_pos (by grind only) Cp) Mp,fun t=>?_⟩
  have Rg := frame_div_nonnegative _ _ (le_of_lt (gp t)) (qp t)
  have E := div_mul_cancel (a:=g t) (show q t≠0 by have H:=qp t;grind only)
  have R := (realAbs_bounds (g t/q t)).2.2
  have V := bd t
  have B := mul_le_mul_of_nonneg_left (show g t/q t≤M by grind only) (le_of_lt (qp t))
  have T := mul_le_mul_of_nonneg_left (uv t) (mul_nonneg (le_of_lt Cp) (le_of_lt (gp t)))
  have A := mul_le_mul_of_nonneg_left (show g t≤M*q t by grind only) (mul_nonneg (le_of_lt Cp) (le_of_lt (vP t)))
  have Z := lo t
  grind only

set_option maxHeartbeats 4000000 in
theorem regular_prior_pair_signed_room_compared
    (delta g u v : Nat→R)
    (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t) (uv : ∀ t,u t≤2*v t)
    (old : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (delta t/(g t*u t))≤C) :
    ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (delta t/(g t*v t))≤C := by
  obtain ⟨C,C0,N,bd⟩ := old
  refine ⟨2*C,mul_nonneg (by grind only) C0,N,fun t ht=>?_⟩
  have P := mul_pos (gp t) (up t)
  have Q := mul_pos (gp t) (vp t)
  have eq (x y : R) (yp : 0<y) : realAbs (x/y)=realAbs x/y := by
    have h : x/y=(1/y)*x := by grind only
    rw [h,site_abs_mul_nonnegative _ _ (le_of_lt (inverse_positive_of_positive _ yp))]
    grind only
  have H := bd t ht
  rw [eq _ _ P] at H
  rw [eq _ _ Q]
  have I := div_mul_cancel (a:=realAbs (delta t)) (show g t*u t≠0 by grind only)
  have J := div_mul_cancel (a:=realAbs (delta t)) (show g t*v t≠0 by grind only)
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (le_of_lt P)
  have M := mul_le_mul_of_nonneg_left (uv t) (mul_nonneg C0 (le_of_lt (gp t)))
  apply positive_scale_le_cancel Q
  grind only

set_option maxHeartbeats 5100000 in
theorem regular_reblend_preserves_historical_slow_reference
    (s w q g N N' : Nat→R) (wp : ∀ t,0<w t) (qp : ∀ t,0<q t) (Np : ∀ t,0<N t)
    (gEq : ∀ t,g t=w t*N t)
    (sw : RealConverges (fun t=>s t/w t) 0) (gap : RealConverges (fun t=>g t/q t) 0)
    (mass : RealConverges (fun t=>s t*N t*N' t) 0) :
    let w' := fun t=>q t/N t
    let combined := fun t=>N t*N' t
    (∀ t,0<w' t) ∧ (∀ t,w' t*combined t=q t*N' t) ∧
    RealConverges (fun t=>s t/w' t) 0 ∧ RealConverges (fun t=>s t*combined t) 0 := by
  intro w' combined
  have Wp t : 0<w' t := (dual_positive_quantities_nonzero _ _ (qp t) (Np t)).2.2.2
  refine ⟨Wp,?_,?_,?_⟩
  · intro t
    have D := div_mul_cancel (a:=q t) (show N t≠0 by have P:=Np t;grind only)
    dsimp [w',combined]
    grind only
  · have eq t : s t/w' t=(s t/w t)*(g t/q t) := by
      have A := div_mul_cancel (a:=s t) (show w t≠0 by have H:=wp t;grind only)
      have B := div_mul_cancel (a:=g t) (show q t≠0 by have H:=qp t;grind only)
      have C := div_mul_cancel (a:=q t) (show N t≠0 by have H:=Np t;grind only)
      change w' t*N t=q t at C
      have D := div_mul_cancel (a:=s t) (show w' t≠0 by have H:=Wp t;grind only)
      have I := div_mul_cancel (a:=1) (show q t≠0 by have H:=qp t;grind only)
      have Y := gEq t
      have V : (s t/w' t)*q t=((s t/w t)*(g t/q t))*q t := by grind only
      have X := congrArg (fun x:R=>x*(1/q t)) V
      grind only
    simpa only [eq,AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ sw gap
  · have E t : s t*combined t=s t*N t*N' t := by dsimp [combined];grind only
    simpa only [E] using mass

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
