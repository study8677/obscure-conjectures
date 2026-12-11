import AWGNScaledBoundaryReceiverRecovery
import AWGNRelativeScoreFinitePrefix

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 2300000 in
theorem scaled_boundary_error_extend_prefix (U P s : Nat→R) (K : R) (J : Nat)
    (b : ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (s (t+J)*(U (t+J)-P (t+J)))≤e t*(s (t+J)*(K-U (t+J)))+h t) :
    ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (s t*(U t-P t))≤e t*(s t*(K-U t))+h t := by
  obtain ⟨e,h,e0,h0,eL,hL,bd⟩ := b
  let E := fun t=>if J≤t then e (t-J) else 0
  let H := fun t=>if J≤t then h (t-J) else realAbs (s t*(U t-P t))
  have El : RealConverges E 0 := by
    intro eps ep
    obtain ⟨T,Tp⟩ := eL eps ep
    refine ⟨T+J,fun t ht=>?_⟩
    simpa only [E,ite_eq_left (show J≤t by omega)] using Tp (t-J) (by omega)
  have Hl : RealConverges H 0 := by
    intro eps ep
    obtain ⟨T,Tp⟩ := hL eps ep
    refine ⟨T+J,fun t ht=>?_⟩
    simpa only [H,ite_eq_left (show J≤t by omega)] using Tp (t-J) (by omega)
  refine ⟨E,H,?_,?_,El,Hl,?_⟩
  · intro t
    by_cases q : J≤t
    · simpa only [E,ite_eq_left q] using e0 (t-J)
    · simp only [E,ite_eq_right q];exact AwgnFieldToolkit.le_refl
  · intro t
    by_cases q : J≤t
    · simpa only [H,ite_eq_left q] using h0 (t-J)
    · simpa only [H,ite_eq_right q] using (realAbs_bounds (s t*(U t-P t))).1
  · intro t
    by_cases q : J≤t
    · have Q : t-J+J=t := by omega
      simpa only [E,H,ite_eq_left q,Q] using bd (t-J)
    · simp only [E,H,ite_eq_right q,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
      exact AwgnFieldToolkit.le_refl

theorem scaled_boundary_limit_extend_prefix (f : Nat→R) (v : R) (J : Nat)
    (L : RealConverges (fun t=>f (t+J)) v) : RealConverges f v := by
  intro eps ep
  obtain ⟨T,Tp⟩ := L eps ep
  refine ⟨T+J,fun t ht=>?_⟩
  have E : t-J+J=t := by omega
  simpa only [E] using Tp (t-J) (by omega)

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
