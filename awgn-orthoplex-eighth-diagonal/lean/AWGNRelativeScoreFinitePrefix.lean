import AWGNScaledRowRelativeScoreTail

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 1200000 in
theorem relative_score_tail_remove_shift (U P : Nat→R) (K : R) (J : Nat)
    (cap : ∀ t,U t≤K)
    (H : RelativeScoreTail (fun t=>U (t+J)) (fun t=>P (t+J)) K) :
    RelativeScoreTail U P K := by
  obtain ⟨_,er,ea,er0,ea0,erL,eaL,ok⟩ := H
  let A := fun t=>if J≤t then er (t-J) else 0
  let B := fun t=>if J≤t then ea (t-J) else realAbs (U t-P t)
  refine ⟨cap,A,B,?_,?_,?_,?_,?_⟩
  · intro t;unfold A;split
    · exact er0 _
    · exact AwgnFieldToolkit.le_refl
  · intro t;unfold B;split
    · exact ea0 _
    · exact (realAbs_bounds _).1
  · intro ε hp
    obtain ⟨N,h⟩ := erL ε hp
    refine ⟨N+J,fun t hT=>?_⟩
    have hJ : J≤t := by omega
    unfold A
    rw [ite_eq_left hJ]
    exact h _ (by omega)
  · intro ε hp
    obtain ⟨N,h⟩ := eaL ε hp
    refine ⟨N+J,fun t hT=>?_⟩
    have hJ : J≤t := by omega
    unfold B
    rw [ite_eq_left hJ]
    exact h _ (by omega)
  · intro t
    by_cases hJ : J≤t
    · have h := ok (t-J)
      dsimp only at h
      rw [show t-J+J=t by omega] at h
      simpa only [A,B,ite_eq_left hJ] using h
    · simp only [A,B,ite_eq_right hJ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
      exact AwgnFieldToolkit.le_refl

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
