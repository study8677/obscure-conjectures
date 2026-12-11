import AWGNDualPhysicalBounds
import AWGNNestedRoomFiniteMass
import AWGNThreePairMergeEntryRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 15000000 in
theorem opposed_blend_cross_historical_gauge {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu : Nat→R) (K c g : R)
    (cp : 0<c)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t j,0<β t j)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (ca : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*(lam t*α t i))
    (cb : ∀ t i,mu t*β t i≤2*γ t i ∧ γ t i≤2*(mu t*β t i))
    (cross : ∀ t i j,dot (A t i) (B t j)≤K)
    (aL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (bL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rL : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (dL : RealConverges (fun t=>w t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t)))) g) :
    (∀ i j,NestedDirectedSharpGauges s (fun t=>θ t i) (fun t=>γ t j) (fun t=>K-dot (A t i) (B t j))) ∧
    (∀ i j,NestedDirectedSharpGauges s (fun t=>γ t j) (fun t=>θ t i) (fun t=>K-dot (B t j) (A t i))) := by
  let ratio := fun t=>w t*(mu t/lam t)/u t
  have pos t : 0<ratio t := (dual_positive_quantities_nonzero _ _
    (mul_pos (wp t) ((dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2)) (up t)).2.2.2
  obtain ⟨C,Cp,CB⟩ := dual_global_positive_bound_of_convergence _ _ dL
  obtain ⟨Rmax,Rp,RB⟩ := dual_global_positive_bound_of_convergence _ _ rL
  have invL := convergent_inverse_of_positive_limit ratio c cp rL
  obtain ⟨Rinv,Ip,IB⟩ := dual_global_positive_bound_of_convergence _ _ invL
  have bound t i j : ((w t*α t i)*(u t*β t j))*(K-dot (A t i) (B t j))≤C := by
    have E := (dual_cross_deficit_entry_budget (A t) (B t) (α t) (β t) K
      (fun i=>le_of_lt (ap t i)) (fun i=>le_of_lt (bp t i)) (am t) (bm t) (cross t)).2 i j
    have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E (le_of_lt (mul_pos (wp t) (up t)))
    have H := (realAbs_bounds (w t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t))))).2
    have G := CB t
    grind only
  let η := fun t=>lam t/w t
  let η' := fun t=>mu t/u t
  have ηp t : 0<η t := (dual_positive_quantities_nonzero _ _ (lp t) (wp t)).2.2.2
  have η'p t : 0<η' t := (dual_positive_quantities_nonzero _ _ (mp t) (up t)).2.2.2
  have aEta t : η t*w t=lam t := div_mul_cancel (show w t≠0 by have Z:=wp t;grind only)
  have bEta t : η' t*u t=mu t := div_mul_cancel (show u t≠0 by have Z:=up t;grind only)
  have bEq t : ratio t*η t=η' t := by
    have a := aEta t
    have rEq := div_mul_cancel (a:=w t*(mu t/lam t)) (show u t≠0 by have Z:=up t;grind only)
    change ratio t*u t=_ at rEq
    have U := div_mul_cancel (a:=mu t) (show lam t≠0 by have Z:=lp t;grind only)
    have V := bEta t
    have cancel := div_mul_cancel (a:=(1:R)) (show u t≠0 by have Z:=up t;grind only)
    have J := congrArg (fun p:R=>p*(1/u t)) (show (ratio t*η t)*u t=η' t*u t by grind only)
    grind only
  have aEq t : (1/ratio t)*η' t=η t := by
    have P := div_mul_cancel (a:=(1:R)) (show ratio t≠0 by have Z:=pos t;grind only)
    have H := bEq t
    grind only
  have half : 0<(1/2:R) := (dual_positive_quantities_nonzero _ _ (by grind only) (by grind only)).2.2.2
  constructor
  · intro i j
    refine ⟨(fun t=>w t*α t i),(fun t=>u t*β t j),η,1/2,2*Rmax,C,
      (fun t=>mul_pos (wp t) (ap t i)),(fun t=>mul_pos (up t) (bp t j)),ηp,half,
      (by grind only),le_of_lt Cp,?_,?_,(fun t=>bound t i j),aL i⟩
    · intro t
      have P := ca t i
      have Q := aEta t
      have C := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
      have D := mul_pos (lp t) (ap t i)
      have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left P.1 (le_of_lt half)
      grind only
    · intro t
      have P := cb t j
      have Q := bEta t
      have E := bEq t
      have RR := (realAbs_bounds (ratio t)).2
      have U := RB t
      have H : ratio t≤Rmax := by grind only
      have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H
        (le_of_lt (mul_pos (show (0:R)<2 by grind only) (mul_pos (ηp t) (mul_pos (up t) (bp t j)))))
      have L : ratio t*(2*(η t*(u t*β t j)))=2*(mu t*β t j) := by grind only
      have R' : Rmax*(2*(η t*(u t*β t j)))=(2*Rmax)*η t*(u t*β t j) := by grind only
      rw [L,R'] at G
      exact AwgnFieldToolkit.le_trans P.2 G
  · intro i j
    refine ⟨(fun t=>u t*β t j),(fun t=>w t*α t i),η',1/2,2*Rinv,C,
      (fun t=>mul_pos (up t) (bp t j)),(fun t=>mul_pos (wp t) (ap t i)),η'p,half,
      (by grind only),le_of_lt Cp,?_,?_,?_,bL j⟩
    · intro t
      have P := cb t j
      have Q := bEta t
      have C := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
      have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left P.1 (le_of_lt half)
      grind only
    · intro t
      have P := ca t i
      have Q := aEta t
      have E := aEq t
      have RR := (realAbs_bounds (1/ratio t)).2
      have U := IB t
      have H : 1/ratio t≤Rinv := by grind only
      have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H
        (le_of_lt (mul_pos (show (0:R)<2 by grind only) (mul_pos (η'p t) (mul_pos (wp t) (ap t i)))))
      have L : (1/ratio t)*(2*(η' t*(w t*α t i)))=2*(lam t*α t i) := by grind only
      have R' : Rinv*(2*(η' t*(w t*α t i)))=(2*Rinv)*η' t*(w t*α t i) := by grind only
      rw [L,R'] at G
      exact AwgnFieldToolkit.le_trans P.2 G
    · intro t
      rw [dot_comm (B t j),AwgnFieldToolkit.mul_comm (u t*β t j)]
      exact bound t i j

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
