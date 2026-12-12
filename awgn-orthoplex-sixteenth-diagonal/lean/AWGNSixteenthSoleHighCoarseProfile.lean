import Lean

namespace AwgnCompletion

/-- Arithmetic inventory of h ≥ 10 after the verified geometric exclusions.
The conclusion is only a necessary label profile, not realizability. -/
theorem d16_sole_high_coarse_profile {h a b q : Nat}
    (height : a+b+q=h) (lo : 10≤h) (hi : h≤12) (qlo : 2≤q) (qh : q≤a)
    (tight : a+b<8) (_nonPureTwo : ¬(q=2 ∧ b=0)) (nonPureSeven : ¬(a=7 ∧ b=0))
    (nonTenPureFour : ¬(h=10 ∧ q=4 ∧ b=0))
    (nonTenPureFive : ¬(h=10 ∧ q=5 ∧ b=0))
    (nonTenThreeOne : ¬(h=10 ∧ q=3 ∧ b=1 ∧ a=6))
    (nonTenFiveMixed : ¬(h=10 ∧ q+b=5 ∧ a=5 ∧ (q=3∨q=4)))
    (nonTenSix : ¬(h=10 ∧ q=4 ∧ b=2 ∧ a=4))
    (noTenOther₀ : ¬(h=10 ∧ q=3 ∧ b=4 ∧ a=3))
    (noTenOther₁ : ¬(h=10 ∧ q=3 ∧ b=3 ∧ a=4))
    (noFive : ¬(11≤h ∧ a=5)) (noSix : ¬(11≤h ∧ a=6)) :
    (h,a,b,q)=(11,4,3,4) := by
  have aa0 : a≤6 := by
    by_cases j : a=7
    · have k : b=0 := by omega
      exact (nonPureSeven ⟨j,k⟩).elim
    · omega
  have h10 : h≠10 := by
    intro e
    subst h
    have split : a=2∨a=3∨a=4∨a=5∨a=6 := by omega
    rcases split with e|e|e|e|e <;> subst a <;> omega
  have h11 : 11≤h := by omega
  have a5 : a≠5 := fun e=>noFive ⟨h11,e⟩
  have a6 : a≠6 := fun e=>noSix ⟨h11,e⟩
  have top : a≤4 := by omega
  have aa : a=4 := by omega
  have hh : h=11 := by omega
  have bb : b=3 := by omega
  have qq : q=4 := by omega
  rw [hh,aa,bb,qq]

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
