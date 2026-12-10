import AWGNPartialSpanMovingBalanceDensity
import AWGNPhysicalDualPairNormalizer
import AWGNDualThreeBlockScaleLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

set_option maxHeartbeats 1700000 in
/-- Given stable positive barycentrics on the normalized sources, a macro
that diverges beyond their combined density has room to use the original
normalized source columns directly, with no matching of individual rates. -/
theorem simplex_density_rate_room {k d : Nat}
    (Y : Nat→Fin k→Fin d→R) (α lam u N : Nat→Fin k→R)
    (s w den : Nat→R) (v : Fin k→Fin d→R) (vM : Fin d→R) (l : Fin k→R)
    (wp : ∀ t,0<w t) (dp : ∀ t,0<den t) (up : ∀ t i,0<u t i)
    (lp : ∀ i,0<l i) (ll : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (lamP : ∀ t i,0<lam t i) (lm : finSum l=1) (lz : coordinates v l=(fun _=>0))
    (vm : ∃ j,vM j≠0)
    (de : ∀ t i,α t i=lam t i*u t i/den t)
    (un : ∀ t i,u t i*N t i=1)
    (yl : ∀ i j,RealConverges (fun t=>u t i*Y t i j) (v i j))
    (ml : ∀ j,RealConverges (fun t=>w t*coordinates (Y t) (α t) j) (vM j))
    (sl : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    let PA := fun t=>finSum (fun i=>α t i*N t i)
    (∀ t i,0<α t i) ∧
    RealConverges (fun t=>den t/w t) 0 ∧
    (∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0) ∧
    (∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) ∧
    RealConverges (fun t=>1/(w t*PA t)) 0 := by
  intro PA
  have ap t i : 0<α t i := by
    rw [de]
    exact (dual_positive_quantities_nonzero _ _ (mul_pos (lamP t i) (up t i)) (dp t)).2.2.2
  have mv t i : α t i*den t=lam t i*u t i := by
    rw [de]
    exact div_mul_cancel (by have H:=dp t;grind only)
  have dL j : RealConverges (fun t=>den t*coordinates (Y t) (α t) j) 0 := by
    have L := limit_finSum (fun t i=>lam t i*(u t i*Y t i j)) (fun i=>l i*v i j)
      (fun i=>limit_mul _ _ _ _ (ll i) (yl i j))
    have z : finSum (fun i=>l i*v i j)=0 := congrFun lz j
    have E : (fun t=>den t*coordinates (Y t) (α t) j)=(fun t=>finSum (fun i=>lam t i*(u t i*Y t i j))) := by
      funext t
      unfold coordinates
      rw [←finSum_scale]
      apply congrArg finSum
      funext i
      have A := mv t i
      grind only
    rwa [z,←E] at L
  obtain ⟨j,jn⟩ := vm
  have dW := vanishing_to_nonzero_scale_ratio (fun t=>coordinates (Y t) (α t) j) den w _ jn wp (dL j) (ml j)
  have eq t i : (lam t i)*(u t i/(w t*α t i))=den t/w t := by
    have wn : w t≠0 := by have H:=wp t;grind only
    have pn : w t*α t i≠0 := (dual_positive_quantities_nonzero _ _ (wp t) (ap t i)).2.2.1
    have E := div_mul_cancel (a:=u t i) pn
    have G := div_mul_cancel (a:=den t) wn
    have A := mv t i
    have H : (lam t i*(u t i/(w t*α t i)))*(w t*α t i)=(den t/w t)*(w t*α t i) := by grind only
    have J := div_mul_cancel (a:=1) pn
    have T := congrArg (fun x:R=>x*(1/(w t*α t i))) H
    grind only
  have ul i : RealConverges (fun t=>u t i/(w t*α t i)) 0 := by
    have L : RealConverges (fun t=>(lam t i)*(u t i/(w t*α t i))) 0 := by simpa only [eq] using dW
    have H := recovery_limit_when_weight_positive _ _ _ _ (lp i) (ll i) L
    simpa only [show (0:R)/l i=0 by grind only] using H
  have sr i : RealConverges (fun t=>s t/(w t*α t i)) 0 := by
    have H := limit_mul _ _ _ _ (sl i) (ul i)
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : (fun t=>s t*N t i*(u t i/(w t*α t i)))=(fun t=>s t/(w t*α t i)) := by
      funext t
      have pn : w t*α t i≠0 := (dual_positive_quantities_nonzero _ _ (wp t) (ap t i)).2.2.1
      have E := div_mul_cancel (a:=u t i) pn
      have G := div_mul_cancel (a:=s t) pn
      have J := div_mul_cancel (a:=1) pn
      have A := un t i
      have T : s t*N t i*(u t i/(w t*α t i))*(w t*α t i)=(s t/(w t*α t i))*(w t*α t i) := by grind only
      have X := congrArg (fun x:R=>x*(1/(w t*α t i))) T
      grind only
    rwa [E] at H
  refine ⟨ap,dW,ul,sr,?_⟩
  let J := fun t=>finSum (lam t)
  have JL : RealConverges J 1 := by
    have H := limit_finSum lam l ll
    rwa [lm] at H
  have jE t : den t*PA t=J t := by
    unfold PA J
    rw [←finSum_scale]
    apply congrArg finSum
    funext i
    have E := mv t i
    have A := un t i
    grind only
  have Jp t : 0<J t := by
    have nk : 0<k := by
      by_cases hk : k=0
      · subst k
        rw [AwgnFieldProjection.finSum_zero_size] at lm
        grind only
      · omega
    exact positive_weight_mass _ nk (lamP t)
  have PApos t : 0<PA t := by
    have E := jE t
    have H := Jp t
    by_cases q : 0<PA t
    · exact q
    · have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show PA t≤0 by grind only) (le_of_lt (dp t))
      grind only
  have EE t : J t*(1/(w t*PA t))=den t/w t := by
    have E := jE t
    have wn : w t≠0 := by have H:=wp t;grind only
    have pn : w t*PA t≠0 := (dual_positive_quantities_nonzero _ _ (wp t) (PApos t)).2.2.1
    have A := div_mul_cancel (a:=1) pn
    have B := div_mul_cancel (a:=den t) wn
    have T : (J t*(1/(w t*PA t)))*(w t*PA t)=(den t/w t)*(w t*PA t) := by grind only
    have G := congrArg (fun x:R=>x*(1/(w t*PA t))) T
    grind only
  have Q : RealConverges (fun t=>J t*(1/(w t*PA t))) 0 := by simpa only [EE] using dW
  have H := recovery_limit_when_weight_positive J _ 1 0 (by grind only) JL Q
  simpa only [show (0:R)/1=0 by grind only] using H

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
