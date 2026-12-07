import Std

theorem targetBudget (n a t : Nat) (h₁ : n ≤ 16+a)
    (h₂ : n+2*a ≤ 4*t) (ht : t ≤ 6) : n ≤ 18 := by omega

theorem remaining : (29 : Nat)-2=27 := by decide

#print axioms targetBudget
#print axioms remaining
