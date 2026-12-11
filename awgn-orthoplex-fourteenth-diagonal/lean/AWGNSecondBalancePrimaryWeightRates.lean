import AWGNSecondBalanceReserve
import AWGNSecondBalanceCrossRates

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The primary convex weights may be small. Their inverse cost is still
negligible relative to the already-shrunk macro and physical scale. -/
theorem primary_weights_leave_cross_rate_room
    (a b h k s w u v : Nat→R) (p q : R)
    (pp : 0<p) (qn : q<0)
    (ap : ∀ t,0<a t) (bp : ∀ t,0<b t)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (wu : RealConverges (fun t=>u t/w t) 0) (wv : RealConverges (fun t=>v t/w t) 0)
    (su : RealConverges (fun t=>s t/u t) 0) (sv : RealConverges (fun t=>s t/v t) 0)
    (hL : RealConverges (fun t=>u t*h t) p) (kL : RealConverges (fun t=>v t*k t) q)
    (m : ∀ t,a t+b t=1) (bal : ∃ N,∀ t,N≤t→a t*h t+b t*k t=0) :
    RealConverges (fun t=>s t/(w t*a t)) 0 ∧
    RealConverges (fun t=>s t/(w t*b t)) 0 := by
  let Z := fun t=>(v t/w t)*(u t*h t)-(u t/w t)*(v t*k t)
  have Zl : RealConverges Z 0 := by
    have A := limit_mul _ _ _ _ wv hL
    have B := limit_mul _ _ _ _ wu kL
    rw [AwgnFieldToolkit.zero_mul] at A B
    have C := limit_sub _ _ _ _ A B
    have DD : (0:R)-0=0 := by grind only
    rwa [DD] at C
  have Ek : RealConverges (fun t=> -(v t*k t)) (-q) := limit_neg _ _ kL
  obtain ⟨Na,Ha⟩ := limit_strict_positive_eventually Ek (show 0< -q by grind only)
  obtain ⟨Nb,Hb⟩ := limit_strict_positive_eventually hL pp
  obtain ⟨N,HN⟩ := bal
  have AZ : RealConverges (fun t=>Z t/(-(v t*k t))) 0 := by
    have X := stable_ratio_from_scaled_limits Z (fun t=> -(v t*k t)) (fun _=>1) 0 (-q)
      (by grind only) (by simpa only [Lean.Grind.Semiring.one_mul] using Zl)
      (by simpa only [Lean.Grind.Semiring.one_mul] using Ek) ⟨Na,fun t ht=>by have T:=Ha t ht;grind only⟩
    rwa [show (0:R)/(-q)=0 by grind only] at X
  have BZ : RealConverges (fun t=>Z t/(u t*h t)) 0 := by
    have X := stable_ratio_from_scaled_limits Z (fun t=>u t*h t) (fun _=>1) 0 p pp
      (by simpa only [Lean.Grind.Semiring.one_mul] using Zl)
      (by simpa only [Lean.Grind.Semiring.one_mul] using hL) ⟨Nb,fun t ht=>by have T:=Hb t ht;grind only⟩
    rwa [show (0:R)/p=0 by grind only] at X
  have F := limit_mul _ _ _ _ su AZ
  have G := limit_mul _ _ _ _ sv BZ
  rw [AwgnFieldToolkit.zero_mul] at F G
  refine ⟨?_,?_⟩
  · apply limit_congr_eventually_equal _ _ _ F
    refine ⟨Na+N,fun t ht=>?_⟩
    have E : v t*k t≠0 := by have H:=Ha t (by omega);grind only
    have c0 : (u t/w t)*w t=u t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
    have c1 : (v t/w t)*w t=v t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
    have c2 : (s t/u t)*u t=s t := AwgnFieldToolkit.div_mul_cancel (by have H:=up t;grind only)
    have c3 : (Z t/(-(v t*k t)))*(-(v t*k t))=Z t := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have c4 := (primary_pair_exact_weight_reserve _ _ _ _ (m t) (HN t (by omega))).1
    have ZE : Z t*(w t*a t)=u t*(-(v t*k t)) := by
      calc
        _=((v t/w t)*w t)*(u t*h t*a t)-((u t/w t)*w t)*(v t*k t*a t) := by unfold Z;grind only
        _=u t*v t*((h t-k t)*a t) := by rw [c0,c1];grind only
        _=_ := by rw [c4];grind only
    have ZZ : (Z t/(-(v t*k t)))*(w t*a t)=u t := by
      have X : (((Z t/(-(v t*k t)))*(w t*a t))-u t)*(-(v t*k t))=0 := by grind only
      have C : ((1:R)/ (-(v t*k t)))* (-(v t*k t))=1 := AwgnFieldToolkit.div_mul_cancel (by grind only)
      have Y:=congrArg (fun z:R=>z*((1:R)/ (-(v t*k t)))) X
      grind only
    have W : w t*a t≠0 := by have H:=AwgnFieldToolkit.mul_pos (wp t) (ap t);grind only
    have Eq : (s t/(w t*a t))*(w t*a t)=s t := AwgnFieldToolkit.div_mul_cancel W
    have inv : ((1:R)/(w t*a t))*(w t*a t)=1 := AwgnFieldToolkit.div_mul_cancel W
    have Aeq : ((s t/u t)*(Z t/(-(v t*k t)))-s t/(w t*a t))*(w t*a t)=0 := by grind only
    have J := congrArg (fun z:R=>z*((1:R)/(w t*a t))) Aeq
    grind only
  · apply limit_congr_eventually_equal _ _ _ G
    refine ⟨Nb+N,fun t ht=>?_⟩
    have E : u t*h t≠0 := by have H:=Hb t (by omega);grind only
    have c0 : (u t/w t)*w t=u t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
    have c1 : (v t/w t)*w t=v t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
    have c2 : (s t/v t)*v t=s t := AwgnFieldToolkit.div_mul_cancel (by have H:=vp t;grind only)
    have c3 : (Z t/(u t*h t))*(u t*h t)=Z t := AwgnFieldToolkit.div_mul_cancel E
    have c4 := (primary_pair_exact_weight_reserve _ _ _ _ (m t) (HN t (by omega))).2
    have ZE : Z t*(w t*b t)=v t*(u t*h t) := by
      calc
        _=((v t/w t)*w t)*(u t*h t*b t)-((u t/w t)*w t)*(v t*k t*b t) := by unfold Z;grind only
        _=v t*u t*((h t-k t)*b t) := by rw [c0,c1];grind only
        _=_ := by rw [c4];grind only
    have ZZ : (Z t/(u t*h t))*(w t*b t)=v t := by
      have X : (((Z t/(u t*h t)))*(w t*b t)-v t)*(u t*h t)=0 := by grind only
      have C : ((1:R)/(u t*h t))*(u t*h t)=1 := AwgnFieldToolkit.div_mul_cancel E
      have Y:=congrArg (fun z:R=>z*((1:R)/(u t*h t))) X
      grind only
    have W : w t*b t≠0 := by have H:=AwgnFieldToolkit.mul_pos (wp t) (bp t);grind only
    have Eq : (s t/(w t*b t))*(w t*b t)=s t := AwgnFieldToolkit.div_mul_cancel W
    have inv : ((1:R)/(w t*b t))*(w t*b t)=1 := AwgnFieldToolkit.div_mul_cancel W
    have Aeq : ((s t/v t)*(Z t/(u t*h t))-s t/(w t*b t))*(w t*b t)=0 := by grind only
    have J := congrArg (fun z:R=>z*((1:R)/(w t*b t))) Aeq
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
