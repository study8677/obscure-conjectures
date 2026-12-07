import Std

theorem degreeSumImpossible (k₁ k₂ k₃ k₄ : Nat)
    (h₁ : 2*k₁ ≥ 6) (h₂ : 2*k₂ ≥ 6) (h₃ : 2*k₃ ≥ 6) (h₄ : 2*k₄ ≥ 6) :
    2*k₁+2*k₂+2*k₃+2*k₄ ≠ 22 := by omega

theorem incompatiblePairs :
    (16 : Nat) * 2^15 = 524288 ∧ 8*4-22 = 5*2 := by decide

#print axioms degreeSumImpossible
#print axioms incompatiblePairs
