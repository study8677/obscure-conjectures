import AWGNMovingManyAtomCorrection
import AWGNNestedHistoricalRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2400000 in
theorem many_atom_signed_room_refine {a b : Nat}
    (δ : Nat→Fin b→Fin a→R) (g κ : Nat→R) (α : Nat→Fin a→R)
    (gp : ∀ t,0<g t) (kp : ∀ t,0<κ t) (αp : ∀ t i,0<α t i)
    (L : RealConverges (fun t=>g t/κ t) 0)
    (bound : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (δ t j i/(g t*α t i))≤C) :
    ∀ j i,RealConverges (fun t=>δ t j i/(κ t*α t i)) 0 ∧
       (∃ N,∀ t,N≤t→realAbs (δ t j i/(κ t*α t i))≤2) := by
  intro j i
  have Abs (δ g α : R) (gp : 0<g) (ap : 0<α) :
      realAbs (δ/(g*α))=realAbs δ/(g*α) := by
    have p := AwgnFieldToolkit.mul_pos gp ap
    have q := le_of_lt (inverse_positive_of_positive _ p)
    have E : δ/(g*α)=(1/(g*α))*δ := by grind only
    rw [E,site_abs_mul_nonnegative _ _ q]
    grind only
  obtain ⟨C,C0,J,B⟩ := bound j i
  have old : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→0≤realAbs (δ t j i)/(g t*α t i) ∧
      realAbs (δ t j i)/(g t*α t i)≤C := by
    refine ⟨C,C0,J,fun t ht=>?_⟩
    refine ⟨frame_div_nonnegative _ _ (realAbs_bounds _).1 (AwgnFieldToolkit.mul_pos (gp t) (αp t i)),?_⟩
    exact (Abs _ _ _ (gp t) (αp t i)) ▸ B t ht
  have ⟨X,N,P⟩ := nested_room_refine_by_finer_gauge (fun t=>realAbs (δ t j i)) g κ
    (fun t=>α t i) gp kp (fun t=>αp t i) L old
  refine ⟨limit_from_real_abs_zero _ (by simpa only [Abs _ _ _ (kp _) (αp _ i)] using X),N,?_⟩
  intro t ht
  rw [Abs _ _ _ (kp t) (αp t i)]
  exact (P t ht).2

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
