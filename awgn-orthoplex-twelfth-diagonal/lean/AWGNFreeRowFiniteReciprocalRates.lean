import AWGNDualRatioCrossRoom
import AWGNMovingFrameNormalization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 1600000 in
/-- A finite reciprocal limit includes the constant-one profile of a
single unbalanced heavy owner. The free-to-heavy entry remains small after changing
the relative scales of the heavy groups. -/
theorem dual_free_row_cross_ratio_vanishes_with_finite_reciprocal
    (s w u r PA PB LB : Nat→R) (c l : R) (cp : 0<c)
    (wn : ∀ t,w t≠0) (un : ∀ t,u t≠0) (rn : ∀ t,r t≠0) (pn : ∀ t,PB t≠0)
    (aL : RealConverges (fun t=>s t*s t*PA t*w t) 0)
    (bL : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (pL : RealConverges (fun t=>1/(u t*PB t)) l)
    (rL : RealConverges (fun t=>w t*r t/u t) c) :
    RealConverges (fun t=>s t*s t*s t*s t*PA t*LB t/r t) 0 := by
  have Rinv := convergent_inverse_of_positive_limit _ _ cp rL
  have L := limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ aL bL) pL) Rinv
  simp only [AwgnFieldToolkit.zero_mul] at L
  have id (s w u r PA PB LB : R) (wn : w≠0) (un : u≠0) (rn : r≠0) (pn : PB≠0) :
      ((s*s*PA*w)*(s*s*LB*PB))*(1/(u*PB))*(1/(w*r/u))=s*s*s*s*PA*LB/r := by
    have nz (x y : R) (xn : x≠0) (yn : y≠0) : x*y≠0 := by
      have J := div_mul_cancel (a:=1) xn
      intro z
      have E := congrArg (fun u:R=>(1/x)*u) z
      grind only
    have p := div_mul_cancel (a:=1) (nz u PB un pn)
    have q := div_mul_cancel (a:=w*r) un
    have v : w*r/u≠0 := by
      intro h
      rw [h,AwgnFieldToolkit.zero_mul] at q
      exact (nz w r wn rn) q.symm
    have J := div_mul_cancel (a:=1) v
    have K := congrArg (fun u:R=>u*(1/(w*r/u))) q
    have d := div_mul_cancel (a:=s*s*s*s*PA*LB) rn
    have I := div_mul_cancel (a:=1) (nz u r un rn)
    have eq1 : (1/(w*r/u))*(w*r)=u := by grind only
    have E :
        (((s*s*PA*w)*(s*s*LB*PB))*(1/(u*PB))*(1/(w*r/u)))*(u*r)
        =(s*s*s*s*PA*LB/r)*(u*r) := by
      calc
        _=(s*s*s*s*PA*LB)*((1/(w*r/u))*(w*r))*((1/(u*PB))*(u*PB)) := by grind only
        _=(s*s*s*s*PA*LB)*u*1 := by rw [eq1,p]
        _=_ := by grind only
    have G := congrArg (fun x:R=>x*(1/(u*r))) E
    grind only
  have E : (fun t=>((s t*s t*PA t*w t)*(s t*s t*LB t*PB t))*(1/(u t*PB t))*(1/(w t*r t/u t)))=
      (fun t=>s t*s t*s t*s t*PA t*LB t/r t) := funext (fun t=>id _ _ _ _ _ _ _ (wn t) (un t) (rn t) (pn t))
  rwa [E] at L

set_option maxHeartbeats 1600000 in
/-- Pair-A forcing leaked through the free rows still has small absolute
receiver score. The weighted crossed ratio is the corrected ratio. -/
theorem dual_free_row_forcing_vanishes_with_finite_reciprocal
    (s w u r PA LA D : Nat→R) (c g l : R)
    (wn : ∀ t,w t≠0) (un : ∀ t,u t≠0) (pn : ∀ t,PA t≠0)
    (sL : RealConverges s 0) (swL : RealConverges (fun t=>s t/w t) 0)
    (aL : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (pL : RealConverges (fun t=>1/(w t*PA t)) l)
    (rL : RealConverges (fun t=>w t*r t/u t) c)
    (dL : RealConverges (fun t=>w t*u t*D t) g) :
    RealConverges (fun t=>s t*s t*s t*s t*r t*D t*LA t) 0 := by
  have L := limit_mul _ _ _ _
    (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ aL swL) sL) pL) dL) rL
  simp only [AwgnFieldToolkit.zero_mul] at L
  have id (s w u r PA LA D : R) (wn : w≠0) (un : u≠0) (pn : PA≠0) :
      (s*s*LA*PA)*(s/w)*s*(1/(w*PA))*(w*u*D)*(w*r/u)=s*s*s*s*r*D*LA := by
    have nz (x y : R) (xn : x≠0) (yn : y≠0) : x*y≠0 := by
      have J := div_mul_cancel (a:=1) xn
      intro z
      have E := congrArg (fun u:R=>(1/x)*u) z
      grind only
    have J := div_mul_cancel (a:=s) wn
    have K := div_mul_cancel (a:=1) (nz w PA wn pn)
    have P := div_mul_cancel (a:=w*r) un
    calc
      _=s*s*s*LA*D*((s/w)*w)*((1/(w*PA))*(w*PA))*((w*r/u)*u)/w := by
        have Eq := div_mul_cancel (a:=s*s*s*LA*D*((s/w)*w)*((1/(w*PA))*(w*PA))*((w*r/u)*u)) wn
        have I := div_mul_cancel (a:=1) wn
        have H := congrArg (fun x:R=>x*(1/w)) Eq
        grind only
      _=s*s*s*LA*D*s*1*(w*r)/w := by rw [J,K,P]
      _=_ := by
        have Eq := div_mul_cancel (a:=s*s*s*LA*D*s*1*(w*r)) wn
        have I := div_mul_cancel (a:=1) wn
        have H := congrArg (fun x:R=>x*(1/w)) Eq
        grind only
  have E : (fun t=>(s t*s t*LA t*PA t)*(s t/w t)*s t*(1/(w t*PA t))*(w t*u t*D t)*(w t*r t/u t))=
    (fun t=>s t*s t*s t*s t*r t*D t*LA t) := funext (fun t=>id _ _ _ _ _ _ _ (wn t) (un t) (pn t))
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
