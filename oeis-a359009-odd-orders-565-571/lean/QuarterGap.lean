import GenericPuncturedGrid

namespace GeneralOddShell.QuarterGapPilot
open GeneralOddShell

theorem reflected_next {n k i : Nat} (f : Bool) (hi : i+1≤n) :
    if f then ((reflectedPhase n k f (i+1))%n+1)%n=(reflectedPhase n k f i)%n
    else ((reflectedPhase n k f i)%n+1)%n=(reflectedPhase n k f (i+1))%n := by
  cases f
  · simp only [Bool.false_eq_true, ite_false, reflectedPhase, residue_mod_double,
      Nat.mod_add_mod, Nat.add_assoc]
  · simp only [ite_true, reflectedPhase, residue_mod_double, Nat.mod_add_mod]
    rw [show k+(2*n-(i+1))+1=k+(2*n-i) by omega]

theorem punctured_phase_gap_two {n : Nat} (nh : 3≤n) (o₁ o₂ base : Nat)
    (H₁ : (o₁%n+1)%n≠o₂%n) (H₂ : (o₂%n+1)%n≠o₁%n)
    (f : Bool) (i j : Nat) (jb : j≤n) (gap : 2<j-i) :
    ∃ k,i<k ∧ k<j ∧ puncturedGood n o₁ o₂ (reflectedPhase n base f k)=true := by
  let gen := fun k=>reflectedPhase n base f k%n
  have distinct : gen (i+1)≠gen (i+2) :=
    reflected_residue_distinct base f (by omega) (by omega) (by omega)
  have G (k : Nat) (bad : puncturedGood n o₁ o₂ (reflectedPhase n base f k)≠true) :
      gen k=o₁%n ∨ gen k=o₂%n := by
    by_cases A : gen k=o₁%n
    · exact Or.inl A
    by_cases B : gen k=o₂%n
    · exact Or.inr B
    exfalso
    apply bad
    unfold puncturedGood
    change (gen k != o₁%n) && (gen k != o₂%n)=true
    simp [A,B]
  by_cases ok1 : puncturedGood n o₁ o₂ (reflectedPhase n base f (i+1))=true
  · exact ⟨i+1,by omega,by omega,ok1⟩
  by_cases ok2 : puncturedGood n o₁ o₂ (reflectedPhase n base f (i+2))=true
  · exact ⟨i+2,by omega,by omega,ok2⟩
  have step := reflected_next (n := n) (k := base) (i := i+1) f (by omega)
  change (if f then (gen (i+2)+1)%n=gen (i+1) else (gen (i+1)+1)%n=gen (i+2)) at step
  exfalso
  rcases G _ ok1 with A|A <;> rcases G _ ok2 with B|B
  · exact distinct (A.trans B.symm)
  · cases f <;> simp_all
  · cases f <;> simp_all
  · exact distinct (A.trans B.symm)

theorem chord_omitted_residues_not_adjacent {n d : Nat}
    (hd : 0<d) (hdn : 2*d<n) (a : 4*d+1≠n) (b : 4*d≠n+1) :
    (2*d+1)%n≠n-2*d ∧ (n-2*d+1)%n≠2*d := by
  constructor
  · intro e
    by_cases z : 2*d+1<n
    · rw [Nat.mod_eq_of_lt z] at e
      exact a (by omega)
    · have e' : 2*d+1=n := by omega
      rw [e',Nat.mod_self] at e
      omega
  · intro e
    rw [Nat.mod_eq_of_lt (by omega : n-2*d+1<n)] at e
    exact b (by omega)

#print axioms reflected_next
#print axioms punctured_phase_gap_two
#print axioms chord_omitted_residues_not_adjacent

end GeneralOddShell.QuarterGapPilot
