import AWGNManyAtomPhysicalReblend
import AWGNMultistageRegularPhysicalEntries

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (div_mul_cancel le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2200000 in
theorem regular_calibrated_mass_tends_zero
    (q β z : Nat→R) (C : R) (zp : ∀ t,0<z t) (zl : RealConverges z 0)
    (cal : RealConverges (fun t=>q t*β t/z t) C) :
    RealConverges (fun t=>q t*β t) 0 := by
  have H := limit_mul _ _ _ _ cal zl
  have E t : (q t*β t/z t)*z t=q t*β t :=
    div_mul_cancel (a:=q t*β t) (show z t≠0 by have P:=zp t;grind only)
  simpa only [AwgnFieldToolkit.mul_zero,E] using H

set_option maxHeartbeats 4900000 in
theorem regular_nested_mass_room {b : Nat}
    (s w q g N N' : Nat→R) (β z : Nat→Fin b→R) (C : Fin b→R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (qp : ∀ t,0<q t)
    (Np : ∀ t,0<N t) (N'0 : ∀ t,0≤N' t)
    (zp : ∀ t i,0<z t i) (gEq : ∀ t,g t=w t*N t)
    (upper : ∀ t,N' t≤2*(1+finSum (β t)))
    (sn : RealConverges (fun t=>s t*N t) 0) (sw : RealConverges (fun t=>s t/w t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0) (zl : ∀ i,RealConverges (fun t=>z t i) 0)
    (cal : ∀ i,RealConverges (fun t=>q t*β t i/z t i) (C i)) :
    RealConverges (fun t=>s t*N t*N' t) 0 := by
  have B i : RealConverges (fun t=>s t*N t*β t i) 0 := by
    have L := limit_mul _ _ _ _ (limit_mul _ _ _ _ sw gap)
      (regular_calibrated_mass_tends_zero q (fun t=>β t i) (fun t=>z t i) (C i) (fun t=>zp t i) (zl i) (cal i))
    have eq t : (s t/w t*(g t/q t))*(q t*β t i)=s t*N t*β t i := by
      have E := div_mul_cancel (a:=s t) (show w t≠0 by have H:=wp t;grind only)
      have F := div_mul_cancel (a:=g t) (show q t≠0 by have H:=qp t;grind only)
      have G := gEq t
      grind only
    simpa only [eq,AwgnFieldToolkit.zero_mul] using L
  have Sum := limit_finSum _ (fun _=>0) B
  rw [AwgnFieldProjection.finSum_zero] at Sum
  have H := limit_add _ _ _ _ sn Sum
  rw [AwgnFieldToolkit.zero_add] at H
  have E t : s t*N t+finSum (fun i=>s t*N t*β t i)=s t*N t*(1+finSum (β t)) := by
    rw [AwgnFieldProjection.finSum_scale];grind only
  have F := dual_scale_const_limit _ 2 (by simpa only [E] using H :
    RealConverges (fun t=>s t*N t*(1+finSum (β t))) 0)
  apply scaled_bound_limit_zero _ _ F
    (fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (Np t))) (N'0 t))
  intro t
  have R := mul_le_mul_of_nonneg_left (upper t) (mul_nonneg (le_of_lt (sp t)) (le_of_lt (Np t)))
  grind only

set_option maxHeartbeats 5200000 in
theorem regular_new_mass_scaled_room {b : Nat}
    (s q N : Nat→R) (β z : Nat→Fin b→R) (C : Fin b→R)
    (sp : ∀ t,0<s t) (qp : ∀ t,0<q t) (N0 : ∀ t,0≤N t)
    (up : ∀ t,N t≤2*(1+finSum (β t)))
    (sz : RealConverges s 0) (qz : RealConverges q 0)
    (zp : ∀ t i,0<z t i) (zl : ∀ i,RealConverges (fun t=>z t i) 0)
    (cal : ∀ i,RealConverges (fun t=>q t*β t i/z t i) (C i)) :
    RealConverges (fun t=>s t*N t*q t) 0 := by
  have B i := regular_calibrated_mass_tends_zero q (fun t=>β t i) (fun t=>z t i) (C i) (fun t=>zp t i) (zl i) (cal i)
  have Sum := limit_finSum _ (fun _=>0) B
  rw [AwgnFieldProjection.finSum_zero] at Sum
  have A := limit_add _ _ _ _ qz Sum
  rw [AwgnFieldToolkit.zero_add] at A
  have E t : q t+finSum (fun i=>q t*β t i)=q t*(1+finSum (β t)) := by
    rw [AwgnFieldProjection.finSum_scale];grind only
  have H := limit_mul _ _ _ _ sz (by simpa only [E] using A :
    RealConverges (fun t=>q t*(1+finSum (β t))) 0)
  rw [AwgnFieldToolkit.zero_mul] at H
  have F := dual_scale_const_limit _ 2 H
  apply scaled_bound_limit_zero _ _ F
    (fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (N0 t)) (le_of_lt (qp t)))
  intro t
  have R := mul_le_mul_of_nonneg_left (up t) (mul_nonneg (le_of_lt (sp t)) (le_of_lt (qp t)))
  grind only

set_option maxHeartbeats 6200000 in
theorem regular_prior_pair_free_after_reblend
    (s N N' A L u α : Nat→R) (J : R)
    (sp : ∀ t,0<s t) (_Np : ∀ t,0<N t) (N'p : ∀ t,0<N' t)
    (uP : ∀ t,0<u t) (A0 : ∀ t,0≤A t) (L0 : ∀ t,0≤L t) (_J0 : 0≤J)
    (major : ∀ t,A t≤L t*α t) (box : ∀ t,α t≤J*N t*u t)
    (sm : RealConverges (fun t=>s t*s t*L t) 0) (mn : RealConverges (fun t=>s t*N t*N' t) 0) :
    RealConverges (fun t=>s t*s t*s t*A t/(u t/N' t)) 0 := by
  have H := limit_mul _ _ _ _ sm mn
  rw [AwgnFieldToolkit.zero_mul] at H
  have C := dual_scale_const_limit _ J H
  apply scaled_bound_limit_zero _ _ C
  · intro t
    have h := (dual_positive_quantities_nonzero _ _ (uP t) (N'p t)).2.2.2
    have P := le_of_lt (sp t)
    exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg (mul_nonneg P P) P) (A0 t)) h
  · intro t
    have majorB := AwgnFieldToolkit.le_trans (major t) (mul_le_mul_of_nonneg_left (box t) (L0 t))
    have T := (dual_positive_quantities_nonzero _ _ (uP t) (N'p t)).2.2.2
    have U := div_mul_cancel (a:=u t) (show N' t≠0 by have H:=N'p t;grind only)
    have D := div_mul_cancel (a:=s t*s t*s t*A t) (show u t/N' t≠0 by grind only)
    have E := div_mul_cancel (a:=1) (show u t/N' t≠0 by grind only)
    have P := le_of_lt (sp t)
    have X := mul_le_mul_of_nonneg_left majorB (mul_nonneg (mul_nonneg P P) P)
    apply positive_scale_le_cancel (c:=u t/N' t) T
    grind only

set_option maxHeartbeats 6800000 in
theorem regular_calibrated_singleton_free_after_reblend
    (s z q N A u : Nat→R) (C : R)
    (zp : ∀ t,0<z t) (qp : ∀ t,0<q t) (Np : ∀ t,0<N t) (uP : ∀ t,0<u t)
    (pA : ∀ t,z t*A t=1)
    (rz : RealConverges (fun t=>s t/z t) 0)
    (mass : RealConverges (fun t=>s t*N t*q t) 0) (Cp : 0<C)
    (cal : RealConverges (fun t=>q t*u t/z t) C) :
    RealConverges (fun t=>s t*s t*s t*A t/(u t/N t)) 0 := by
  have inv := convergent_inverse_of_positive_limit _ _ Cp cal
  have H := limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ rz rz) mass) inv
  have eq t : ((s t/z t)*(s t/z t)*(s t*N t*q t))*(1/(q t*u t/z t))=
      s t*s t*s t*A t/(u t/N t) := by
    have P := (dual_positive_quantities_nonzero _ _
      (mul_pos (qp t) (uP t)) (zp t)).2.2.2
    have Q := (dual_positive_quantities_nonzero _ _ (uP t) (Np t)).2.2.2
    have zp' : z t≠0 := by have I:=zp t;grind only
    have J := div_mul_cancel (a:=s t) zp'
    have I := div_mul_cancel (a:=q t*u t) zp'
    have W := div_mul_cancel (a:=1) (show q t*u t/z t≠0 by grind only)
    have U := div_mul_cancel (a:=u t) (show N t≠0 by have I:=Np t;grind only)
    have V := div_mul_cancel (a:=1) (show u t/N t≠0 by grind only)
    have S := div_mul_cancel (a:=s t*s t*s t*A t) (show u t/N t≠0 by grind only)
    have B := pA t
    have aeq : q t*u t/(q t*u t/z t)=z t := by grind only
    have ab : ((s t/z t)*(s t/z t)*(s t*N t*q t))*(1/(q t*u t/z t))*(u t/N t)=
        (s t/z t)*(s t/z t)*s t*z t := by grind only
    have ac : (s t/z t)*z t*A t=(s t/z t) := by rw [show ∀ a b c:R,a*b*c=a*(b*c) by intros;grind only,B];grind only
    have ad : (s t/z t)=s t*A t := by rw [←J];have E:=ac;grind only
    have ae : (s t/z t)*(s t/z t)*s t*z t=s t*s t*s t*A t := by grind only
    have E := congrArg (fun x:R=>x*(1/(u t/N t))) (ab.trans (ae.trans S.symm))
    grind only
  simpa only [eq,AwgnFieldToolkit.zero_mul] using H

set_option maxHeartbeats 4900000 in
theorem regular_free_room_preserved_by_comparable_weight
    (s P u v N : Nat→R) (sp : ∀ t,0<s t) (P0 : ∀ t,0≤P t)
    (up : ∀ t,0<u t) (vp : ∀ t,0<v t) (Np : ∀ t,0<N t)
    (lo : ∀ t,u t≤2*v t) (old : RealConverges (fun t=>s t*s t*s t*P t/(u t/N t)) 0) :
    RealConverges (fun t=>s t*s t*s t*P t/(v t/N t)) 0 := by
  have H := dual_scale_const_limit _ 2 old
  apply scaled_bound_limit_zero _ _ H
  · intro t
    have T := (dual_positive_quantities_nonzero _ _ (vp t) (Np t)).2.2.2
    have P := le_of_lt (sp t)
    exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg (mul_nonneg P P) P) (P0 t)) T
  · intro t
    let L := s t*s t*s t*P t
    let U := u t/N t
    let V := v t/N t
    have PU : 0<U := (dual_positive_quantities_nonzero _ _ (up t) (Np t)).2.2.2
    have PV : 0<V := (dual_positive_quantities_nonzero _ _ (vp t) (Np t)).2.2.2
    have I := inverse_positive_of_positive _ (Np t)
    have M := mul_le_mul_of_nonneg_left (lo t) (le_of_lt I)
    have N0 : 0≤L := by
      have H := le_of_lt (sp t)
      exact mul_nonneg (mul_nonneg (mul_nonneg H H) H) (P0 t)
    have lf : 0≤L/U := frame_div_nonnegative _ _ N0 PU
    have H := div_mul_cancel (a:=L) (show U≠0 by grind only)
    have J := div_mul_cancel (a:=L) (show V≠0 by grind only)
    have UU : U≤2*V := by dsimp [U,V];grind only
    have B := mul_le_mul_of_nonneg_left UU lf
    change L/V≤2*(L/U)
    apply positive_scale_le_cancel PV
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
