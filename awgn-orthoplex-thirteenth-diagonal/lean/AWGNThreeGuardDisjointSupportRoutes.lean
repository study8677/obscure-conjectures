import AWGNThreeRegularSupportCensus
import AWGNPolarComplementGuardTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem three_guard_disjoint_support_routes (c b : Fin 3→R)
    (c0 : ∀ i,0≤c i) (b0 : ∀ i,0≤b i)
    (cn : ∃ i,0<c i) (bn : ∃ i,0<b i)
    (dis : ∀ i,0<c i→b i=0) :
    (∀ i,0<c i ∨ 0<b i) ∨
    ∃ i j l : Fin 3,i≠j ∧ i≠l ∧ j≠l ∧ 0<c i ∧ 0<b j ∧
      (∀ k,k≠i→c k=0) ∧ (∀ k,k≠j→b k=0) := by
  classical
  by_cases cover : ∀ i,0<c i ∨ 0<b i
  · exact Or.inl cover
  · right
    obtain ⟨i,ip⟩ := cn
    obtain ⟨j,jp⟩ := bn
    have ex : ∃ l, c l=0 ∧ b l=0 := by
      by_cases E : ∃ l,c l=0 ∧ b l=0
      · exact E
      · exfalso
        apply cover
        intro a
        by_cases H : 0<c a
        · exact Or.inl H
        · right
          have U := c0 a
          have V := b0 a
          have W : c a=0 := by grind only
          have Q : b a≠0 := fun h=>E ⟨a,W,h⟩
          grind only
    obtain ⟨l,cz,bz⟩ := ex
    have ij : i≠j := by intro e;have h:=dis i ip;rw [e] at h;grind only
    have il : i≠l := by intro e;rw [e,cz] at ip;grind only
    have jl : j≠l := by intro e;rw [e,bz] at jp;grind only
    have tri a : a=i∨a=j∨a=l := by
      by_cases ai : a=i
      · exact Or.inl ai
      by_cases aj : a=j
      · exact Or.inr (Or.inl aj)
      right;right
      apply Fin.ext
      have hi:=i.isLt
      have hj:=j.isLt
      have hl:=l.isLt
      have ha:=a.isLt
      have IJ : i.val≠j.val := fun e=>ij (Fin.ext e)
      have IL : i.val≠l.val := fun e=>il (Fin.ext e)
      have JL : j.val≠l.val := fun e=>jl (Fin.ext e)
      have AI : a.val≠i.val := fun e=>ai (Fin.ext e)
      have AJ : a.val≠j.val := fun e=>aj (Fin.ext e)
      omega
    have ci : c j=0 := by
      by_cases q : c j=0
      · exact q
      · have H:=c0 j
        have P := dis j (by grind only)
        grind only
    refine ⟨i,j,l,ij,il,jl,ip,jp,?_,?_⟩
    · intro k kn
      rcases tri k with h|h|h
      · exact False.elim (kn h)
      · rw [h];exact ci
      · rw [h];exact cz
    · intro k kn
      rcases tri k with h|h|h
      · rw [h];exact dis i ip
      · exact False.elim (kn h)
      · rw [h];exact bz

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
