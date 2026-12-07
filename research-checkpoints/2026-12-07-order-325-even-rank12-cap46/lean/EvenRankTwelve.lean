import Lean

namespace EvenRankTwelve

def chooseTwo (n : Nat) : Nat := n * (n - 1) / 2

theorem upper (d s : Nat) (slots : d + s ≤ 12) (neighbors : 2*d + s = 20) :
    d + 2*chooseTwo d + d*s + chooseTwo s + 4*d ≤ 140 := by
  have h : (d = 8 ∧ s = 4) ∨ (d = 9 ∧ s = 2) ∨ (d = 10 ∧ s = 0) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem triangleGap :
    140 < (684 + 8*4/2)/2 - 8*chooseTwo 4 - (36 - 8*4/2)*(2*4) := by decide

#print axioms chooseTwo
#print axioms upper
#print axioms triangleGap

end EvenRankTwelve
