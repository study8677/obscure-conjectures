import AWGNStableThreeReferenceBalance
import AWGNSecondPhysicalRowBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 900000 in
/-- If both original rays dwarf the macro, so does their convex mean
profile. The two source rates need not be comparable. -/
theorem reciprocal_pair_mean_profile_vanishes
    (w : Nat→R) (a u N : Nat→Fin 2→R)
    (wp : ∀ t,0<w t) (ap : ∀ t i,0≤a t i) (am : ∀ t,finSum (a t)=1)
    (up : ∀ t i,0<u t i) (np : ∀ t i,0<N t i) (inv : ∀ t i,u t i*N t i=1)
    (ul : ∀ i,RealConverges (fun t=>u t i/w t) 0) :
    let P := fun t=>finSum (fun i=>a t i*N t i)
    RealConverges (fun t=>1/(w t*P t)) 0 := by
  intro P
  have mix t : a t 0+a t 1=1 := by
    have H := am t
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
    exact H
  have pp t : 0<P t := by
    have J := mix t
    have H : P t=a t 0*N t 0+a t 1*N t 1 := by
      unfold P
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [H]
    by_cases A : 0<a t 0
    · have P := mul_pos A (np t 0)
      have Q := mul_nonneg (ap t 1) (le_of_lt (np t 1))
      grind only
    · have ax := ap t 0
      have B : 0<a t 1 := by grind only
      have P := mul_nonneg (ap t 0) (le_of_lt (np t 0))
      have Q := mul_pos B (np t 1)
      grind only
  have bound t : 0≤1/(w t*P t) ∧ 1/(w t*P t)≤u t 0/w t+u t 1/w t := by
    have hp := mul_pos (wp t) (pp t)
    have a0 := ap t 0
    have a1 := ap t 1
    have P0 := mul_nonneg (le_of_lt (up t 1)) (mul_nonneg a0 (le_of_lt (np t 0)))
    have P1 := mul_nonneg (le_of_lt (up t 0)) (mul_nonneg a1 (le_of_lt (np t 1)))
    have M := mix t
    have H : P t=a t 0*N t 0+a t 1*N t 1 := by
      unfold P
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    have T0 := inv t 0
    have T1 := inv t 1
    have N : (u t 0+u t 1)*P t≥1 := by
      rw [H]
      have A := congrArg (fun x:R=>a t 0*x) T0
      have B := congrArg (fun x:R=>a t 1*x) T1
      grind only
    have R := div_mul_cancel (a:=1) (show w t*P t≠0 by grind only)
    have J0 := div_mul_cancel (a:=u t 0) (show w t≠0 by have K:=wp t;grind only)
    have J1 := div_mul_cancel (a:=u t 1) (show w t≠0 by have K:=wp t;grind only)
    refine ⟨le_of_lt (inverse_positive_of_positive _ hp),?_⟩
    apply positive_scale_le_cancel hp
    have AA := congrArg (fun x:R=>P t*x) J0
    have BB := congrArg (fun x:R=>P t*x) J1
    grind only
  have H := limit_add _ _ _ _ (ul 0) (ul 1)
  rw [AwgnFieldToolkit.zero_add] at H
  exact nonnegative_squeeze_zero _ _ H (fun t=>(bound t).1) (fun t=>(bound t).2)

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
