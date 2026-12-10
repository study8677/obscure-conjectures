import AWGNSecondBalanceScaleDrop
import AWGNOppositeBalancedMacroRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos le_of_lt)

private theorem cancel_right_positive_eq {a b c : R} (pos : 0<c) (eq : a*c=b*c) : a=b := by
  have C : c*a=c*b := by
    rw [AwgnFieldToolkit.mul_comm c a,AwgnFieldToolkit.mul_comm c b,eq]
  exact AwgnFieldToolkit.le_antisymm
    (positive_scale_le_cancel pos (by rw [C];exact AwgnFieldToolkit.le_refl))
    (positive_scale_le_cancel pos (by rw [C];exact AwgnFieldToolkit.le_refl))

 /-- A divergent second macro has a different scale from both its old
primary anchors and the previously added exterior group. The rates
used by the third weighted deficit budget vanish for all of them. -/
theorem third_balance_scale_room_after_second_macro {d : Nat}
    (P : Nat→Fin d→R) (v : Fin d→R) (s w r u b : Nat→R) (θ : Nat→Fin 2→R) (c : R)
    (vn : ∃ j,v j≠0) (cp : 0<c)
    (wp : ∀ t,0<w t) (rp : ∀ t,0<r t) (up : ∀ t,0<u t)
    (bp : ∀ t,0<b t) (θp : ∀ t i,0<θ t i)
    (Pnew : ∀ j,RealConverges (fun t=>u t*P t j) (v j))
    (Pold : ∀ j,RealConverges (fun t=>w t*(1+r t)*P t j) 0)
    (θL : ∀ i,RealConverges (fun t=>s t/(w t*θ t i)) 0)
    (bL : RealConverges (fun t=>s t/b t) 0)
    (rL : RealConverges (fun t=>w t*r t/b t) c) :
    let μ := fun t=>u t/(1+r t)
    RealConverges (fun t=>w t/μ t) 0 ∧
    (∀ i,RealConverges (fun t=>s t/(μ t*θ t i)) 0) ∧
    RealConverges (fun t=>s t/(μ t*r t)) 0 := by
  intro μ
  have t0 t : 0<1+r t := by have H:=rp t;grind only
  have μP t : 0<μ t := by
    have H := mul_pos (up t) (inverse_positive_of_positive _ (t0 t))
    dsimp [μ];grind only
  have μE t : μ t*(1+r t)=u t :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=t0 t;grind only)
  obtain ⟨j,hj⟩ := vn
  have gL := vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>w t*(1+r t)) u
    (v j) hj up (Pold j) (Pnew j)
  have eq : (fun t=>w t*(1+r t)/u t)=(fun t=>w t/μ t) := by
    funext t
    have A : (w t/μ t)*μ t=w t := AwgnFieldToolkit.div_mul_cancel (by have H:=μP t;grind only)
    have B : (w t*(1+r t)/u t)*u t=w t*(1+r t) := AwgnFieldToolkit.div_mul_cancel (by have H:=up t;grind only)
    apply cancel_right_positive_eq (up t)
    calc
      _=w t*(1+r t) := B
      _=((w t/μ t)*μ t)*(1+r t) := by rw [A]
      _=(w t/μ t)*(μ t*(1+r t)) := by grind only
      _=_ := by rw [μE]

  rw [eq] at gL
  have times (z : Nat→R) (zp : ∀ t,0<z t)
      (h : RealConverges (fun t=>s t/(w t*z t)) 0) :
      RealConverges (fun t=>s t/(μ t*z t)) 0 := by
    have L := limit_mul _ _ _ _ h gL
    rw [AwgnFieldToolkit.zero_mul] at L
    have E : (fun t=>s t/(w t*z t)*(w t/μ t))=(fun t=>s t/(μ t*z t)) := by
      funext t
      have W : (s t/(w t*z t))*(w t*z t)=s t :=
        AwgnFieldToolkit.div_mul_cancel (by have T:=mul_pos (wp t) (zp t);grind only)
      have A : (w t/μ t)*μ t=w t := AwgnFieldToolkit.div_mul_cancel (by have H:=μP t;grind only)
      have B : (s t/(μ t*z t))*(μ t*z t)=s t :=
        AwgnFieldToolkit.div_mul_cancel (by have T:=mul_pos (μP t) (zp t);grind only)
      apply cancel_right_positive_eq (mul_pos (μP t) (zp t))
      calc
        _=(s t/(w t*z t))*(((w t/μ t)*μ t)*z t) := by grind only
        _=s t := by rw [A,W]
        _=_ := B.symm
    rwa [E] at L
  refine ⟨gL,fun i=>times (fun t=>θ t i) (fun t=>θp t i) (θL i),times r rp ?_⟩
  have L : RealConverges (fun t=>(s t/b t)/(w t*r t/b t)) 0 := by
    have H := stable_ratio_from_scaled_limits (fun t=>s t/b t) (fun t=>w t*r t/b t)
      (fun _=>1) 0 c cp (by simpa only [Lean.Grind.Semiring.one_mul] using bL)
      (by simpa only [Lean.Grind.Semiring.one_mul] using rL) ⟨0,fun t _=>?_⟩
    · rwa [show (0:R)/c=0 by grind only] at H
    · intro E
      have B : (w t*r t/b t)*b t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have P:=bp t;grind only)
      have P := mul_pos (wp t) (rp t)
      rw [E,AwgnFieldToolkit.zero_mul] at B
      grind only
  have E : (fun t=>(s t/b t)/(w t*r t/b t))=(fun t=>s t/(w t*r t)) := by
    funext t
    have B : (w t*r t/b t)*b t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have P:=bp t;grind only)
    have A : (s t/b t)*b t=s t := AwgnFieldToolkit.div_mul_cancel (by have P:=bp t;grind only)
    have Base : (s t/(w t*r t))*(w t*r t)=s t :=
      AwgnFieldToolkit.div_mul_cancel (by have P:=mul_pos (wp t) (rp t);grind only)
    have nz : w t*r t/b t≠0 := by intro E;rw [E,AwgnFieldToolkit.zero_mul] at B;have P:=mul_pos (wp t) (rp t);grind only
    have Q : ((s t/b t)/(w t*r t/b t))*(w t*r t/b t)=s t/b t := AwgnFieldToolkit.div_mul_cancel nz
    apply cancel_right_positive_eq (mul_pos (wp t) (rp t))
    let z := (s t/b t)/(w t*r t/b t)
    calc
      _=z*((w t*r t/b t)*b t) := by rw [B]
      _=(z*(w t*r t/b t))*b t := by grind only
      _=s t := by rw [Q,A]
      _=_ := Base.symm
  rwa [E] at L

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
