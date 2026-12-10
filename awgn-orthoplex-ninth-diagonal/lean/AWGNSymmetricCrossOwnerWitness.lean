import AWGNNestedOwnerPairLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos div_mul_cancel)

set_option maxHeartbeats 1600000 in
theorem owner_cross_rate_witness_both
    (s ti tj gap ai aj wi wj li lj D : Nat→R) (d r : R)
    (Rp : ∀ t,0<ai t ∧ 0<aj t ∧ 0<wi t ∧ 0<wj t ∧ 0<li t ∧ 0<lj t)
    (ilo : ∀ t,li t*ai t≤2*ti t) (jlo : ∀ t,lj t*aj t≤2*tj t)
    (ihi : ∀ t,ti t≤2*(li t*ai t)) (jhi : ∀ t,tj t≤2*(lj t*aj t))
    (G0 : ∀ t,0≤D t ∧ (ai t*aj t)*gap t≤D t)
    (dl : RealConverges (fun t=>wi t*wj t*D t) d)
    (rp : 0<r) (rl : RealConverges (fun t=>wi t*(lj t/li t)/wj t) r)
    (ri : RealConverges (fun t=>s t/(wi t*ai t)) 0)
    (rj : RealConverges (fun t=>s t/(wj t*aj t)) 0) :
    OwnerCrossRateWitness s ti tj gap ∧ OwnerCrossRateWitness s tj ti gap := by
  refine ⟨⟨ai,aj,wi,wj,li,lj,D,d,r,Rp,ilo,jhi,G0,dl,rl,ri⟩,?_⟩
  have rr := convergent_inverse_of_positive_limit _ _ rp rl
  have E : (fun t=>1/(wi t*(lj t/li t)/wj t))=(fun t=>wj t*(li t/lj t)/wi t) := by
    funext t
    have wiP := (Rp t).2.2.1
    have wjP := (Rp t).2.2.2.1
    have liP := (Rp t).2.2.2.2.1
    have ljP := (Rp t).2.2.2.2.2
    have A := div_mul_cancel (a:=wi t*(lj t/li t)) (show wj t≠0 by grind only)
    have B := div_mul_cancel (a:=wj t*(li t/lj t)) (show wi t≠0 by grind only)
    have C := div_mul_cancel (a:=lj t) (show li t≠0 by grind only)
    have D := div_mul_cancel (a:=li t) (show lj t≠0 by grind only)
    have po := (dual_positive_quantities_nonzero _ _ (mul_pos wiP
      (dual_positive_quantities_nonzero _ _ ljP liP).2.2.2) wjP).2.2.2
    have R1 := div_mul_cancel (a:=1) (show wi t*(lj t/li t)/wj t≠0 by grind only)
    have eq : (wi t*(lj t/li t)/wj t)*(wj t*(li t/lj t)/wi t)=1 := by grind only
    have X := congrArg (fun x:R=>x*(1/(wi t*(lj t/li t)/wj t))) eq
    grind only
  rw [E] at rr
  refine ⟨aj,ai,wj,wi,lj,li,D,d,1/r,fun t=>?_,jlo,ihi,fun t=>?_,?_,rr,rj⟩
  · exact ⟨(Rp t).2.1,(Rp t).1,(Rp t).2.2.2.1,(Rp t).2.2.1,(Rp t).2.2.2.2.2,(Rp t).2.2.2.2.1⟩
  · have G := G0 t
    exact ⟨G.1,by have H:=G.2;grind only⟩
  · have E' : (fun t=>wj t*wi t*D t)=(fun t=>wi t*wj t*D t) := by funext t;grind only
    rwa [E']

theorem mass_normalized_pair_rate_invariant
    (w u l m v : Nat→R)
    (vp : ∀ t,0<v t) (lp : ∀ t,0<l t) (r : R)
    (rl : RealConverges (fun t=>w t*(m t/l t)/u t) r) :
    RealConverges (fun t=>w t*((v t*m t)/(v t*l t))/u t) r := by
  have E t : (v t*m t)/(v t*l t)=m t/l t := by
    have J := div_mul_cancel (a:=m t) (show l t≠0 by have L:=lp t;grind only)
    have V := div_mul_cancel (a:=v t*m t) (show v t*l t≠0 by have Y:=vp t;have X:=lp t;grind only)
    have H := div_mul_cancel (a:=1) (show v t*l t≠0 by have Y:=vp t;have X:=lp t;grind only)
    have X : ((v t*m t)/(v t*l t))*(v t*l t)=(m t/l t)*(v t*l t) := by grind only
    have Q := congrArg (fun a:R=>a*(1/(v t*l t))) X
    grind only
  simpa only [E] using rl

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
