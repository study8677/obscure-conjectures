import PentagonCardinality

namespace A401089.SourceFormula

open PentagonCardinality EvenCardinality

/- The cases below use the congruence conditions and the literal
numerator-then-division form of the OEIS formula. -/

theorem odd_formula (n : Nat) (h : n % 2 = 1) :
    conjectured n = n * (3*n+1) / 2 := by
  have hd : 2 ∣ 3*n+1 := ⟨(3*n+1)/2,by omega⟩
  change (if n%2=1 then n*((3*n+1)/2) else evenNumber n) = _
  rw [ite_eq_left h, Nat.mul_div_assoc n hd]

theorem residues_two_four (n : Nat) (h : n % 6 = 2 ∨ n % 6 = 4) :
    conjectured n = 4*n*n := by
  have hp : ¬ n%2=1 := by omega
  have hd : n%3≠0 := by omega
  simp [conjectured,hp,evenNumber,hd]

theorem residue_six (n : Nat) (h : n % 12 = 6) :
    conjectured n = 4*n*n+25*n := by
  have hp : ¬ n%2=1 := by omega
  have hd : n%3=0 := by omega
  simp [conjectured,hp,evenNumber,hd,h]

theorem residue_zero (n : Nat) (h : n % 12 = 0) :
    conjectured n = 4*n*n+45*n := by
  have hp : ¬ n%2=1 := by omega
  have hd : n%3=0 := by omega
  have hn : n%12≠6 := by omega
  simp [conjectured,hp,evenNumber,hd,hn]

theorem source_cases_exhaustive (n : Nat) :
    n % 2 = 1 ∨ (n % 6 = 2 ∨ n % 6 = 4) ∨ n % 12 = 6 ∨ n % 12 = 0 := by
  omega

end A401089.SourceFormula
