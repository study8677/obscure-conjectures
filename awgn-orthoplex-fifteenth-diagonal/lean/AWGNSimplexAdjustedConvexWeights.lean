import AWGNSimplexDensityRateRoom
import AWGNPhysicalDualConvexBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum finSum_scale finSum_le CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

theorem simplex_adjusted_source_mass_limit {h : Nat}
    (α θ u : Nat→Fin (h+1)→R) (δ : Nat→Fin h→R) (w : Nat→R)
    (am : ∀ t,finSum (α t)=1) (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t)
    (dl : ∀ i,RealConverges (fun t=>δ t i) 0)
    (ul : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0)
    (t0 : ∀ t,θ t 0=α t 0)
    (tS : ∀ t i,θ t i.succ=α t i.succ+δ t i*u t i.succ/w t) :
    RealConverges (fun t=>finSum (θ t)) 1 := by
  let T := fun t (i : Fin h)=>δ t i*u t i.succ/w t
  have TE i : (fun t=>α t i.succ*(δ t i*(u t i.succ/(w t*α t i.succ))))=(fun t=>T t i) := by
    funext t
    obtain ⟨wn,an,pn,_⟩ := dual_positive_quantities_nonzero _ _ (wp t) (ap t i.succ)
    have H := div_mul_cancel (a:=u t i.succ) pn
    have J := div_mul_cancel (a:=δ t i*u t i.succ) wn
    have P := div_mul_cancel (a:=1) pn
    have E : α t i.succ*(δ t i*(u t i.succ/(w t*α t i.succ)))*(w t*α t i.succ)=
        (δ t i*u t i.succ/w t)*(w t*α t i.succ) := by grind only
    have A := congrArg (fun x:R=>x*(1/(w t*α t i.succ))) E
    exact (show _=δ t i*u t i.succ/w t by grind only)
  have tL i : RealConverges (fun t=>T t i) 0 := by
    have L := limit_mul _ _ _ _ (dl i) (ul i.succ)
    rw [AwgnFieldToolkit.zero_mul] at L
    have Q := bounded_weight_times_vanishing (fun t=>α t i.succ) _ (fun t=>le_of_lt (ap t _))
      (fun t=>by have X:=finite_sum_entry_le (α t) (fun i=>le_of_lt (ap t i)) i.succ;rwa [am] at X) L
    rwa [TE] at Q
  have dL : RealConverges (fun t=>finSum (T t)) 0 := by
    have L := limit_finSum T (fun _=>0) tL
    rwa [AwgnFieldProjection.finSum_zero] at L
  have U := limit_add _ _ _ _ (limit_const (1:R)) dL
  rw [AwgnFieldToolkit.add_zero] at U
  have E : (fun t=>1+finSum (T t))=(fun t=>finSum (θ t)) := by
    funext t
    have H := am t
    rw [AwgnFieldProjection.finSum_succ] at H
    rw [AwgnFieldProjection.finSum_succ (θ t),t0]
    have F : (fun i : Fin h=>θ t i.succ)=(fun i=>α t i.succ+T t i) := funext (tS t)
    rw [F,AwgnFieldProjection.finSum_add,←H]
    grind only
  rwa [E] at U

set_option maxHeartbeats 1800000 in
theorem simplex_adjusted_convex_weights {h : Nat}
    (α θ : Nat→Fin (h+1)→R) (w z r : Nat→R) (q : R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (rp : ∀ t,0<r t) (rl : RealConverges (fun t=>w t*r t/z t) q)
    (box : ∀ t i,3*α t i/4≤θ t i ∧ θ t i≤5*α t i/4)
    (mL : RealConverges (fun t=>finSum (θ t)) 1) :
    let M := fun t=>finSum (θ t)
    let total := fun t=>M t+r t
    let lam := fun t=>M t/total t
    let mu := fun t=>r t/total t
    let Θ := fun t i=>θ t i/total t
    (∀ t,0<total t ∧ 0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
    (∀ t,finSum (Θ t)=lam t) ∧
    (∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*lam t*α t i) ∧
    RealConverges (fun t=>w t*(mu t/lam t)/z t) q := by
  intro M total lam mu Θ
  have mp t : 3/4≤M t ∧ M t≤5/4 := by
    have L := finSum_le (fun i=>(3/4:R)*α t i) (θ t) (fun i=>by have J:=(box t i).1;grind only)
    have U := finSum_le (θ t) (fun i=>(5/4:R)*α t i) (fun i=>by have J:=(box t i).2;grind only)
    rw [finSum_scale,am] at L U
    change _≤M t at L
    change M t≤_ at U
    grind only
  have Mp t : 0<M t := by have J:=(mp t).1;grind only
  have Tp t : 0<total t := by dsimp only [total];have A:=Mp t;have B:=rp t;grind only
  have tn t : total t≠0 := by have J:=Tp t;grind only
  have lp t : 0<lam t := (dual_positive_quantities_nonzero _ _ (Mp t) (Tp t)).2.2.2
  have mP t : 0<mu t := (dual_positive_quantities_nonzero _ _ (rp t) (Tp t)).2.2.2
  have lw t : lam t*total t=M t := div_mul_cancel (tn t)
  have mw t : mu t*total t=r t := div_mul_cancel (tn t)
  have inv t := div_mul_cancel (a:=1) (tn t)
  have sum t : lam t+mu t=1 := by
    have E : (lam t+mu t)*total t=total t := by
      have L := lw t;have N:=mw t;dsimp only [total] at *;grind only
    have H := congrArg (fun x:R=>x*(1/total t)) E
    have Z := inv t
    grind only
  refine ⟨fun t=>⟨Tp t,lp t,mP t,sum t⟩,fun t=>?_,fun t i=>?_,?_⟩
  · unfold Θ lam
    have E : (fun i=>θ t i/total t)=(fun i=>(1/total t)*θ t i) := by funext i;grind only
    rw [E,finSum_scale]
    dsimp [M]
    grind only
  · have P := box t i
    have θp : 0<θ t i := by
      have J := mul_pos (show 0<(3/4:R) by grind only) (ap t i)
      grind only
    have Z : 0<Θ t i := (dual_positive_quantities_nonzero _ _ θp (Tp t)).2.2.2
    have D := div_mul_cancel (a:=θ t i) (tn t)
    have D' : Θ t i*total t=θ t i := D
    have L := lw t
    have X := mul_le_mul_of_nonneg_right (mp t).1 (le_of_lt (ap t i))
    have Y := mul_le_mul_of_nonneg_right (mp t).2 (le_of_lt (ap t i))
    have Y1 : M t*α t i≤2*θ t i := by
      have T := mul_le_mul_of_nonneg_left P.1 (show (0:R)≤2 by grind only)
      have N : (5/4:R)*α t i≤2*(3*α t i/4) := by
        have X := mul_nonneg (show 0<=(1/4:R) by grind only) (le_of_lt (ap t i))
        grind only
      exact AwgnFieldToolkit.le_trans Y (AwgnFieldToolkit.le_trans N T)
    have Y2 : θ t i≤2*M t*α t i := by
      have T := mul_le_mul_of_nonneg_left X (show (0:R)≤2 by grind only)
      have N : 5*α t i/4≤2*((3/4:R)*α t i) := by
        have X := mul_nonneg (show 0<=(1/4:R) by grind only) (le_of_lt (ap t i))
        grind only
      exact AwgnFieldToolkit.le_trans P.2 (AwgnFieldToolkit.le_trans N (by grind only))
    refine ⟨Z,?_,?_⟩
    · apply positive_scale_le_cancel (Tp t)
      calc
        _=M t*α t i := by grind only
        _≤2*θ t i := Y1
        _=_ := by grind only
    · apply positive_scale_le_cancel (Tp t)
      calc
        _=θ t i := by grind only
        _≤2*M t*α t i := Y2
        _=_ := by grind only
  · have H := recovery_limit_when_weight_positive M (fun t=>w t*(mu t/lam t)/z t) 1 q
      (by grind only) mL (by
      have E : (fun t=>M t*(w t*(mu t/lam t)/z t))=(fun t=>w t*r t/z t) := by
        funext t
        have lN : lam t≠0 := by have J:=lp t;grind only
        have H := div_mul_cancel (a:=mu t) lN
        have L := lw t
        have P := mw t
        have E : M t*(mu t/lam t)=r t := by grind only
        change M t*((w t*(mu t/lam t))/z t)=(w t*r t)/z t
        grind only
      rwa [E])
    simpa only [show q/(1:R)=q by grind only] using H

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
