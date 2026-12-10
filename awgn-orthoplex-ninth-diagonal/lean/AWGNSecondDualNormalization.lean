import AWGNDivergentDualSecondNormalBalance
import AWGNDivergentDualEffectiveRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 2400000 in
theorem second_dual_normalization_rates
    (Θ Γ : Nat→Fin 2→R) (ν lam mu w u d k e : Nat→R) (c cAB : R)
    (gp : ∀ t i,0<Γ t i) (np : ∀ t,0<ν t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (dp : ∀ t,0<d t) (kp : ∀ t,0<k t) (cp : 0<c)
    (mass : ∀ t,lam t+mu t=1)
    (aM : ∀ t,finSum (Θ t)=lam t)
    (bM : ∀ t,finSum (Γ t)=mu t+e t*u t/k t)
    (rL : RealConverges (fun t=>w t*(mu t/lam t)/u t) cAB)
    (kL : RealConverges k 0) (uL : RealConverges u 0) (dL : RealConverges d 0) (eL : RealConverges e 0)
    (nL : RealConverges (fun t=>k t*ν t/d t) c)
    (wK : RealConverges (fun t=>w t/(k t*lam t)) 0)
    (uK : RealConverges (fun t=>u t/(k t*mu t)) 0) :
    let v := fun t=>1/(finSum (Θ t)+finSum (Γ t)+ν t)
    let ν' := fun t=>v t*ν t
    (∀ t,0<v t) ∧
    (∀ t,finSum (exteriorSites (fun i=>v t*Θ t i) (fun i=>v t*Γ t i) (ν' t))=1) ∧
    RealConverges (fun t=>w t/(v t*lam t)) 0 ∧
    RealConverges (fun t=>u t/(v t*mu t)) 0 ∧
    RealConverges (fun t=>d t/ν' t) 0 ∧
    RealConverges (fun t=>k t*(ν' t/v t)/d t) c ∧
    RealConverges (fun t=>w t*((v t*mu t)/(v t*lam t))/u t) cAB := by
  intro v ν'
  let total := fun t=>finSum (Θ t)+finSum (Γ t)+ν t
  have gP t : 0<finSum (Γ t) := by
    have gt := nonnegative_finSum_term_le (Γ t) (fun i=>le_of_lt (gp t i)) 0
    have p := gp t 0
    grind only
  have totalp t : 0<total t := by
    have E:=aM t
    have A:=lp t
    have B:=gP t
    have C:=np t
    unfold total
    grind only
  have vp t : 0<v t := inverse_positive_of_positive _ (totalp t)
  have vn t : v t≠0 := by have P:=vp t;grind only
  have inv t : v t*total t=1 := div_mul_cancel (by have P:=totalp t;grind only)
  have unit t : finSum (exteriorSites (fun i=>v t*Θ t i) (fun i=>v t*Γ t i) (ν' t))=1 := by
    rw [exterior_sites_finSum,AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_scale]
    have E := inv t
    dsimp [ν',total] at *
    grind only
  have κv : RealConverges (fun t=>k t/v t) 0 := by
    have H := limit_add _ _ _ _ (limit_add _ _ _ _ kL (limit_mul _ _ _ _ eL uL)) (limit_mul _ _ _ _ dL nL)
    simp only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
    have E : (fun t=>k t+e t*u t+d t*(k t*ν t/d t))=(fun t=>k t/v t) := by
      funext t
      have K := div_mul_cancel (a:=k t) (vn t)
      have N := div_mul_cancel (a:=k t*ν t) (show d t≠0 by have P:=dp t;grind only)
      have J := div_mul_cancel (a:=e t*u t) (show k t≠0 by have P:=kp t;grind only)
      have Eq : k t/v t=k t*total t := by
        have U := inv t
        have P := congrArg (fun q:R=>q*total t) K
        grind only
      rw [Eq]
      unfold total
      rw [aM,bM]
      have Z := mass t
      grind only
    rwa [E] at H
  have rateA : RealConverges (fun t=>w t/(v t*lam t)) 0 := by
    have H := limit_mul _ _ _ _ wK κv
    have E : (fun t=>(w t/(k t*lam t))*(k t/v t))=(fun t=>w t/(v t*lam t)) := by
      funext t
      have A := div_mul_cancel (a:=w t) (show k t*lam t≠0 by have PK:=kp t;have PL:=lp t;grind only)
      have B := div_mul_cancel (a:=k t) (vn t)
      have C := div_mul_cancel (a:=1) (show v t*lam t≠0 by have PK:=vp t;have PL:=lp t;grind only)
      have D := div_mul_cancel (a:=w t) (show v t*lam t≠0 by have PK:=vp t;have PL:=lp t;grind only)
      have E : ((w t/(k t*lam t))*(k t/v t))*(v t*lam t)=(w t/(v t*lam t))*(v t*lam t) := by grind only
      have J := congrArg (fun r:R=>r*(1/(v t*lam t))) E
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have rateB : RealConverges (fun t=>u t/(v t*mu t)) 0 := by
    have H := limit_mul _ _ _ _ uK κv
    have E : (fun t=>(u t/(k t*mu t))*(k t/v t))=(fun t=>u t/(v t*mu t)) := by
      funext t
      have A := div_mul_cancel (a:=u t) (show k t*mu t≠0 by have PK:=kp t;have PL:=mp t;grind only)
      have B := div_mul_cancel (a:=k t) (vn t)
      have C := div_mul_cancel (a:=1) (show v t*mu t≠0 by have PK:=vp t;have PL:=mp t;grind only)
      have D := div_mul_cancel (a:=u t) (show v t*mu t≠0 by have PK:=vp t;have PL:=mp t;grind only)
      have E : ((u t/(k t*mu t))*(k t/v t))*(v t*mu t)=(u t/(v t*mu t))*(v t*mu t) := by grind only
      have J := congrArg (fun r:R=>r*(1/(v t*mu t))) E
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have rateD : RealConverges (fun t=>d t/ν' t) 0 := by
    have H := limit_mul _ _ _ _ κv (convergent_inverse_of_positive_limit _ _ cp nL)
    have E : (fun t=>(k t/v t)*(1/(k t*ν t/d t)))=(fun t=>d t/ν' t) := by
      funext t
      have A := div_mul_cancel (a:=k t) (vn t)
      have B := div_mul_cancel (a:=k t*ν t) (show d t≠0 by have P:=dp t;grind only)
      have Bp := (dual_positive_quantities_nonzero _ _ (mul_pos (kp t) (np t)) (dp t)).2.2.2
      have C := div_mul_cancel (a:=1) (show k t*ν t/d t≠0 by grind only)
      have D := div_mul_cancel (a:=1) (show ν' t≠0 by
        have H:=mul_pos (vp t) (np t);change 0<ν' t at H;grind only)
      have E := div_mul_cancel (a:=d t) (show ν' t≠0 by
        have H:=mul_pos (vp t) (np t);change 0<ν' t at H;grind only)
      have Eq : ((k t/v t)*(1/(k t*ν t/d t)))*ν' t=(d t/ν' t)*ν' t := by
        dsimp only [ν']
        calc
          _ = ((k t/v t)*v t)*ν t*(1/(k t*ν t/d t)) := by grind only
          _ = (k t*ν t/d t*d t)*(1/(k t*ν t/d t)) := by rw [A,B]
          _ = _ := by grind only
      have EE := congrArg (fun r:R=>r*(1/ν' t)) Eq
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have E t : ν' t/v t=ν t := by
    have H := div_mul_cancel (a:=ν' t) (vn t)
    have J := div_mul_cancel (a:=1) (vn t)
    dsimp [ν'] at *
    grind only
  have Em t : (v t*mu t)/(v t*lam t)=mu t/lam t := by
    have H := div_mul_cancel (a:=v t*mu t) (show v t*lam t≠0 by have P:=vp t;have M:=lp t;grind only)
    have J := div_mul_cancel (a:=mu t) (show lam t≠0 by have P:=lp t;grind only)
    have L := div_mul_cancel (a:=1) (show v t*lam t≠0 by have P:=vp t;have M:=lp t;grind only)
    have X : ((v t*mu t)/(v t*lam t))*(v t*lam t)=(mu t/lam t)*(v t*lam t) := by grind only
    have Y := congrArg (fun r:R=>r*(1/(v t*lam t))) X
    grind only
  exact ⟨vp,unit,rateA,rateB,rateD,by simpa only [E] using nL,by simpa only [Em] using rL⟩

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
