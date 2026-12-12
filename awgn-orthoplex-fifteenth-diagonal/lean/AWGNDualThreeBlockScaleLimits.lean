import AWGNDualFreeRowRates
import AWGNStableThreeReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left div_mul_cancel)

theorem dual_positive_quantities_nonzero (p q : R) (pp : 0<p) (qp : 0<q) :
    p≠0 ∧ q≠0 ∧ p*q≠0 ∧ 0<p/q := by
  have H := mul_pos pp qp
  have Q := mul_pos pp (inverse_positive_of_positive _ qp)
  grind only

theorem reciprocal_corrected_ratio_swaps_scales
    (w u r : Nat→R) (c : R) (cp : 0<c)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (rp : ∀ t,0<r t)
    (rl : RealConverges (fun t=>w t*r t/u t) c) :
    (∀ t,0<1/r t) ∧ RealConverges (fun t=>u t*(1/r t)/w t) (1/c) := by
  have eq t : u t*(1/r t)/w t=1/(w t*r t/u t) := by
    obtain ⟨wn,un,_,_⟩ := dual_positive_quantities_nonzero _ _ (wp t) (up t)
    obtain ⟨_,rn,mn,zp⟩ := dual_positive_quantities_nonzero (w t*r t) (r t)
      (mul_pos (wp t) (rp t)) (rp t)
    have yn : w t*r t/u t≠0 := by
      have E := (dual_positive_quantities_nonzero _ _ (mul_pos (wp t) (rp t)) (up t)).2.2.2
      grind only
    have a := div_mul_cancel (a:=u t*(1/r t)) wn
    have b := div_mul_cancel (a:=w t*r t) un
    have d := div_mul_cancel (a:=1) rn
    have e := div_mul_cancel (a:=1) yn
    have X : (u t*(1/r t)/w t)*(w t*r t/u t)=1 := by
      have v := div_mul_cancel (a:=1) un
      have T := congrArg (fun x:R=>x*(u t*(1/r t)/w t)) b
      have M : ((u t*(1/r t)/w t)*(w t*r t/u t))*u t=u t := by grind only
      have K := congrArg (fun x:R=>x*(1/u t)) M
      grind only
    have M := congrArg (fun x:R=>x*(1/(w t*r t/u t))) X
    grind only
  exact ⟨fun t=>inverse_positive_of_positive _ (rp t),
    by simpa only [eq] using convergent_inverse_of_positive_limit _ _ cp rl⟩

theorem dual_pair_macro_s_rate {a : Nat} (i : Fin a) (s w : Nat→R) (α : Nat→Fin a→R)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (ap : ∀ t,0<α t i) (a1 : ∀ t,α t i≤1)
    (L : RealConverges (fun t=>s t/(w t*α t i)) 0) : RealConverges (fun t=>s t/w t) 0 := by
  have eq t : α t i*(s t/(w t*α t i))=s t/w t := by
    obtain ⟨wn,_,pn,_⟩ := dual_positive_quantities_nonzero _ _ (wp t) (ap t)
    have H := div_mul_cancel (a:=s t) pn
    have J := div_mul_cancel (a:=s t) wn
    have K := div_mul_cancel (a:=1) wn
    have E := congrArg (fun x:R=>x*(1/w t)) H
    grind only
  apply nonnegative_squeeze_zero _ _ L
  · intro t
    have H := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ (wp t)))
    grind only
  · intro t
    rw [←eq]
    have H := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ (mul_pos (wp t) (ap t))))
    have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (a1 t) H
    grind only

set_option maxHeartbeats 1800000 in
theorem dual_three_block_free_scale_limits
    (s w u lam mu D PA PB LA LB : Nat→R) (c g : R)
    (cp : 0<c) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (lamP : ∀ t,0<lam t) (muP : ∀ t,0<mu t) (one : ∀ t,lam t+mu t=1)
    (pa : ∀ t,0<PA t) (pb : ∀ t,0<PB t)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (uL : RealConverges u 0)
    (aL : RealConverges (fun t=>s t*PA t) 0) (bL : RealConverges (fun t=>s t*PB t) 0)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (bl : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (invA : RealConverges (fun t=>1/(w t*PA t)) 0)
    (invB : RealConverges (fun t=>1/(u t*PB t)) 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (su : RealConverges (fun t=>s t/u t) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (dl : RealConverges (fun t=>w t*u t*D t) g) :
    RealConverges (fun t=>s t*s t*s t*s t*PA t*(LA t+(lam t/mu t)*LB t)) 0 ∧
    RealConverges (fun t=>s t*s t*s t*s t*PB t*(LB t+(mu t/lam t)*LA t)) 0 ∧
    RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) 0 := by
  let r := fun t=>mu t/lam t
  let v := fun t=>1/r t
  have rp t := (dual_positive_quantities_nonzero _ _ (muP t) (lamP t)).2.2.2
  have eq t : v t=lam t/mu t := by
    have z := (dual_positive_quantities_nonzero _ _ (muP t) (lamP t))
    have u := div_mul_cancel (a:=mu t) z.2.1
    have h := div_mul_cancel (a:=1) (show r t≠0 by have H:=rp t;grind only)
    have J := div_mul_cancel (a:=lam t) z.1
    have T := div_mul_cancel (a:=1) z.1
    dsimp [v,r] at h ⊢
    have E : (1/(mu t/lam t))*mu t=lam t := by
      have Q := congrArg (fun x:R=>x*(1/(mu t/lam t))) u
      grind only
    have L := congrArg (fun x:R=>x*(1/mu t)) E
    grind only
  have rev := reciprocal_corrected_ratio_swaps_scales w u r c cp wp up rp rl
  have vc := rev.2
  have vz := rev.1
  have ic := inverse_positive_of_positive _ cp
  have wn t : w t≠0 := by have H:=wp t;grind only
  have un t : u t≠0 := by have H:=up t;grind only
  have rn t : r t≠0 := by have H:=rp t;grind only
  have vn t : v t≠0 := by have H:=vz t;grind only
  have an t : PA t≠0 := by have H:=pa t;grind only
  have bn t : PB t≠0 := by have H:=pb t;grind only
  have s2 := limit_mul _ _ _ _ sL sL
  have s2a := limit_mul _ _ _ _ sL aL
  have s2b := limit_mul _ _ _ _ sL bL
  rw [AwgnFieldToolkit.zero_mul] at s2 s2a s2b
  have aw := limit_mul _ _ _ _ s2a wL
  have bu := limit_mul _ _ _ _ s2b uL
  rw [AwgnFieldToolkit.zero_mul] at aw bu
  rw [show (fun t=>s t*(s t*PA t)*w t)=(fun t=>s t*s t*PA t*w t) by funext t;grind only] at aw
  rw [show (fun t=>s t*(s t*PB t)*u t)=(fun t=>s t*s t*PB t*u t) by funext t;grind only] at bu
  have na := dual_free_row_cross_ratio_vanishes s w u r PA PB LB c cp wn un rn bn aw bl invB rl
  have nb := dual_free_row_cross_ratio_vanishes s u w v PB PA LA (1/c) ic un wn vn an bu al invA vc
  have sa := limit_mul _ _ _ _ s2 al
  have sb := limit_mul _ _ _ _ s2 bl
  rw [AwgnFieldToolkit.zero_mul] at sa sb
  have al' := limit_add _ _ _ _ sa na
  have bl' := limit_add _ _ _ _ sb nb
  rw [AwgnFieldToolkit.zero_add] at al' bl'
  have ea : (fun t=>s t*s t*(s t*s t*LA t*PA t)+s t*s t*s t*s t*PA t*LB t/r t)=
      (fun t=>s t*s t*s t*s t*PA t*(LA t+(lam t/mu t)*LB t)) := by
    funext t
    have E := eq t
    dsimp [v] at E
    rw [←E]
    grind only
  have eb : (fun t=>s t*s t*(s t*s t*LB t*PB t)+s t*s t*s t*s t*PB t*LA t/v t)=
      (fun t=>s t*s t*s t*s t*PB t*(LB t+(mu t/lam t)*LA t)) := by
    funext t
    have H := div_mul_cancel (a:=1) (rn t)
    have J := div_mul_cancel (a:=1) (vn t)
    have K : (1/v t)=r t := by
      have E : v t*r t=1 := H
      have R := congrArg (fun x:R=>x*(1/v t)) E
      grind only
    change _=s t*s t*s t*s t*PB t*(LB t+r t*LA t)
    grind only
  rw [ea] at al'
  rw [eb] at bl'
  have dl' : RealConverges (fun t=>u t*w t*D t) g := by
    simpa only [show (fun t=>w t*u t*D t)=(fun t=>u t*w t*D t) by funext t;grind only] using dl
  have fa := dual_free_row_forcing_vanishes s w u r PA LA D c g wn un an sL sw al invA rl dl
  have fb := dual_free_row_forcing_vanishes s u w v PB LB D (1/c) g un wn bn sL su bl invB vc dl'
  have a1 t : lam t≤1 := by have H:=one t;have Z:=muP t;grind only
  have b1 t : mu t≤1 := by have H:=one t;have Z:=lamP t;grind only
  have La := bounded_weight_times_vanishing lam _ (fun t=>le_of_lt (lamP t)) a1 fa
  have Lb := bounded_weight_times_vanishing mu _ (fun t=>le_of_lt (muP t)) b1 fb
  have L := limit_add _ _ _ _ La Lb
  rw [AwgnFieldToolkit.zero_add] at L
  have E : (fun t=>lam t*(s t*s t*s t*s t*r t*D t*LA t)+mu t*(s t*s t*s t*s t*v t*D t*LB t))=
      (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) := by
    funext t
    have H : r t*lam t=mu t := div_mul_cancel (by have J:=lamP t;grind only)
    have J : v t*mu t=lam t := by rw [eq];exact div_mul_cancel (by have J:=muP t;grind only)
    grind only
  rw [E] at L
  exact ⟨al',bl',L⟩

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
