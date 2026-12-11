import AWGNComparableOwnerEntryLimits
import AWGNDegenerateReceiverLimitBudgets
import AWGNRelativeScoreFinitePrefix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_right div_mul_cancel le_of_lt)

set_option maxHeartbeats 1400000 in
theorem second_dual_room_via_effective_rate
    (s w k lam α θ : Nat→R)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (kp : ∀ t,0<k t)
    (lp : ∀ t,0<lam t) (ap : ∀ t,0<α t) (tp : ∀ t,0<θ t)
    (lo : ∀ t,lam t*α t≤2*θ t)
    (L : RealConverges (fun t=>w t/(k t*lam t)) 0)
    (B : ∃ C:R,0≤C ∧ ∃ J : Nat,∀ t,J≤t→s t/(w t*α t)≤C) :
    RealConverges (fun t=>s t/(k t*θ t)) 0 := by
  obtain ⟨C,C0,J,H⟩ := B
  have lim := dual_scale_const_limit _ (2*C) L
  intro ε ep
  obtain ⟨N,HN⟩ := lim ε ep
  refine ⟨N+J,fun t nt=>?_⟩
  have W := H t (by omega)
  have iP := AwgnFieldToolkit.mul_pos (wp t) (ap t)
  have kP := AwgnFieldToolkit.mul_pos (kp t) (tp t)
  have lP := AwgnFieldToolkit.mul_pos (kp t) (lp t)
  have n : 0≤s t/(k t*θ t) := by
    have B := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ kP))
    grind only
  have p0 : 0≤s t/(w t*α t) := by
    have B := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ iP))
    grind only
  have rl0 := le_of_lt (dual_positive_quantities_nonzero _ _ (wp t) lP).2.2.2
  have Q := mul_le_mul_of_nonneg_right W rl0
  have a := div_mul_cancel (a:=s t) (show w t*α t≠0 by grind only)
  have b := div_mul_cancel (a:=w t) (show k t*lam t≠0 by grind only)
  have c := div_mul_cancel (a:=s t) (show k t*θ t≠0 by grind only)
  have v0 := mul_nonneg (mul_nonneg p0 rl0) (le_of_lt (kp t))
  have T := mul_le_mul_of_nonneg_right (lo t) v0
  have eq : (s t/(w t*α t))*(w t/(k t*lam t))*(k t*(lam t*α t))=s t := by
    calc
      _ = ((s t/(w t*α t))*(w t*α t))*(((w t/(k t*lam t))*(k t*lam t))/w t) := by
        have W := div_mul_cancel (a:=1) (show w t≠0 by have P:=wp t;grind only)
        grind only
      _ = _ := by rw [a,b];grind only
  have upper : s t/(k t*θ t)≤(2*C)*(w t/(k t*lam t)) := by
    apply positive_scale_le_cancel kP
    calc
      _ = s t := by grind only
      _ = (s t/(w t*α t))*(w t/(k t*lam t))*(k t*(lam t*α t)) := eq.symm
      _ ≤ (s t/(w t*α t))*(w t/(k t*lam t))*(k t*(2*θ t)) := by grind only
      _ ≤ _ := by
        have U := mul_le_mul_of_nonneg_right Q (mul_nonneg (show (0:R)≤2 by grind only) (le_of_lt kP))
        grind only
  have O := HN t (by omega)
  dsimp only at O
  constructor <;> grind only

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
