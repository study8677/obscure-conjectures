import AWGNMovingFrameNormalization
import AWGNDualThreeBlockScales

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos div_mul_cancel)

set_option maxHeartbeats 2300000 in
theorem three_owner_normalized_mass_ratio_limits
    (w u v la mu nu : Nat→R) (a b : R)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (lp : ∀ t,0<la t) (mp : ∀ t,0<mu t) (np : ∀ t,0<nu t)
    (mass : ∀ t,la t+mu t+nu t=1)
    (wL : RealConverges w 0) (uL : RealConverges u 0) (vL : RealConverges v 0)
    (ap : 0<a) (bp : 0<b)
    (al : RealConverges (fun t=>w t*(mu t/la t)/u t) a)
    (bl : RealConverges (fun t=>w t*(nu t/la t)/v t) b) :
    RealConverges (fun t=>u t*(la t/mu t)/w t) (1/a) ∧
    RealConverges (fun t=>v t*(la t/nu t)/w t) (1/b) ∧
    RealConverges (fun t=>u t*(nu t/mu t)/v t) (b/a) ∧
    RealConverges (fun t=>v t*(mu t/nu t)/u t) (a/b) ∧
    RealConverges (fun t=>w t/la t) 0 ∧
    RealConverges (fun t=>u t/mu t) 0 ∧
    RealConverges (fun t=>v t/nu t) 0 := by
  let A := fun t=>w t*(mu t/la t)/u t
  let B := fun t=>w t*(nu t/la t)/v t
  have invRat (x y i j : R) (xp : 0<x) (yp : 0<y) (ip : 0<i) (jp : 0<j) :
      1/(x*(j/i)/y)=y*(i/j)/x := by
    have xx := div_mul_cancel (a:=1) (show x≠0 by grind only)
    have yy := div_mul_cancel (a:=1) (show y≠0 by grind only)
    have ii := div_mul_cancel (a:=j) (show i≠0 by grind only)
    have jj := div_mul_cancel (a:=i) (show j≠0 by grind only)
    have Y := div_mul_cancel (a:=x*(j/i)) (show y≠0 by grind only)
    have X := div_mul_cancel (a:=y*(i/j)) (show x≠0 by grind only)
    have pos := (dual_positive_quantities_nonzero _ _ (mul_pos xp
      (dual_positive_quantities_nonzero _ _ jp ip).2.2.2) yp).2.2.2
    have R := div_mul_cancel (a:=1) (show x*(j/i)/y≠0 by grind only)
    have T : (x*(j/i)/y)*(y*(i/j)/x)=1 := by grind only
    have U := congrArg (fun z:R=>z*(1/(x*(j/i)/y))) T
    grind only
  have ua : RealConverges (fun t=>u t*(la t/mu t)/w t) (1/a) := by
    have H := convergent_inverse_of_positive_limit A a ap al
    have E : (fun t=>1/A t)=(fun t=>u t*(la t/mu t)/w t) :=
      funext (fun t=>invRat _ _ _ _ (wp t) (up t) (lp t) (mp t))
    rwa [E] at H
  have vb : RealConverges (fun t=>v t*(la t/nu t)/w t) (1/b) := by
    have H := convergent_inverse_of_positive_limit B b bp bl
    have E : (fun t=>1/B t)=(fun t=>v t*(la t/nu t)/w t) :=
      funext (fun t=>invRat _ _ _ _ (wp t) (vp t) (lp t) (np t))
    rwa [E] at H
  have ratioMul (x y z i j k : R) (xp : 0<x) (yp : 0<y) (zp : 0<z)
      (ip : 0<i) (jp : 0<j) (kp : 0<k) :
      (x*(k/i)/z)*(y*(i/j)/x)=y*(k/j)/z := by
    have X := div_mul_cancel (a:=y*(i/j)) (show x≠0 by grind only)
    have I := div_mul_cancel (a:=k) (show i≠0 by grind only)
    exact (by grind only)
  have rc : RealConverges (fun t=>u t*(nu t/mu t)/v t) (b/a) := by
    have H := limit_mul _ _ _ _ bl ua
    have E : (fun t=>B t*(u t*(la t/mu t)/w t))=(fun t=>u t*(nu t/mu t)/v t) := by
      funext t;exact ratioMul _ _ _ _ _ _ (wp t) (up t) (vp t) (lp t) (mp t) (np t)
    rw [E,show b*(1/a)=b/a by grind only] at H
    exact H
  have rd : RealConverges (fun t=>v t*(mu t/nu t)/u t) (a/b) := by
    have H := limit_mul _ _ _ _ al vb
    have E : (fun t=>A t*(v t*(la t/nu t)/w t))=(fun t=>v t*(mu t/nu t)/u t) := by
      funext t;exact ratioMul _ _ _ _ _ _ (wp t) (vp t) (up t) (lp t) (np t) (mp t)
    rw [E,show a*(1/b)=a/b by grind only] at H
    exact H
  have pp : RealConverges (fun t=>w t/la t) 0 := by
    have H := limit_add _ _ _ _ (limit_add _ _ _ _ wL (limit_mul _ _ _ _ uL al)) (limit_mul _ _ _ _ vL bl)
    have E : (fun t=>w t+u t*A t+v t*B t)=(fun t=>w t/la t) := by
      funext t
      have X := div_mul_cancel (a:=w t*(mu t/la t)) (show u t≠0 by have h:=up t;grind only)
      have Y := div_mul_cancel (a:=w t*(nu t/la t)) (show v t≠0 by have h:=vp t;grind only)
      have P := div_mul_cancel (a:=1) (show la t≠0 by have h:=lp t;grind only)
      have J := mass t
      dsimp [A,B]
      grind only
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.zero_add,E] at H
    exact H
  have qu : RealConverges (fun t=>u t/mu t) 0 := by
    have H := limit_mul _ _ _ _ pp ua
    have E : (fun t=>w t/la t*(u t*(la t/mu t)/w t))=(fun t=>u t/mu t) := by
      funext t
      have X := div_mul_cancel (a:=u t*(la t/mu t)) (show w t≠0 by have h:=wp t;grind only)
      have Y := div_mul_cancel (a:=w t) (show la t≠0 by have h:=lp t;grind only)
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have qv : RealConverges (fun t=>v t/nu t) 0 := by
    have H := limit_mul _ _ _ _ pp vb
    have E : (fun t=>w t/la t*(v t*(la t/nu t)/w t))=(fun t=>v t/nu t) := by
      funext t
      have X := div_mul_cancel (a:=v t*(la t/nu t)) (show w t≠0 by have h:=wp t;grind only)
      have Y := div_mul_cancel (a:=w t) (show la t≠0 by have h:=lp t;grind only)
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  exact ⟨ua,vb,rc,rd,pp,qu,qv⟩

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
