import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNTenthAfterLowOneGuardClosed

namespace AwgnCompletion
local notation "R" => RatCompletion

private theorem last_guard_tail_arithmeticSevenResidual {h a b q g : Nat} (small : h≤6)
    (ct : a+b+g+q=h) (q2 : q=2) (g2 : g=2) (ap : 0<a) (bp : 0<b) :
    h=6 ∧ a=1 ∧ b=1 := by omega

theorem FourteenthLowFamilyLabelsSevenResidual.last_two_guard_census {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (small : h≤6) :
    h=6 ∧ B.a=2 ∧ B.d=3 ∧ ∀ i,B.k i=1 := by
  have cases (i : Fin B.q) : ∃ j : Fin B.q,i≠j := by
    let j := Fin.cast hq.symm (0:Fin 2)
    by_cases h : i=j
    · refine ⟨Fin.cast hq.symm (1:Fin 2),?_⟩
      intro a
      have H := congrArg (fun j : Fin B.q=>j.val) (h.symm.trans a)
      change 0=1 at H
      omega
    · exact ⟨j,h⟩
  have eqs (i j : Fin B.q) (ne : i≠j) : h=6 ∧ B.k i=1 ∧ B.k j=1 := by
    have ct := B.height_count
    rw [←B.two_tail_count hq i j ne] at ct
    exact last_guard_tail_arithmeticSevenResidual small ct hq hb (B.kpos i) (B.kpos j)
  let i : Fin B.q := ⟨0,by rw [hq]; decide⟩
  obtain ⟨j,ne⟩ := cases i
  have H := eqs i j ne
  have ae : B.a=2 := by rw [←B.two_tail_count hq i j ne,H.2.1,H.2.2]
  have de : B.d=3 := by have s:=B.size;omega
  exact ⟨H.1,ae,de,fun i=>by obtain ⟨j,ne⟩ := cases i;exact (eqs i j ne).2.1⟩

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
