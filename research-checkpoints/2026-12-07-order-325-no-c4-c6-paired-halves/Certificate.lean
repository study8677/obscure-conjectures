import Std

theorem bitObstruction (k d m : Int) (hk : k=4 ∨ k=6) :
    k+1-2*d+2*m ≠ 0 ∧ k+1-2*d+2*m ≠ 4 := by omega

theorem chargeMismatch (h n : Nat) :
    ¬ (h+2*n = 62 ∧ h+2*n = 54) := by omega

theorem remaining : (43 : Nat)-14=29 := by decide

#print axioms bitObstruction
#print axioms chargeMismatch
#print axioms remaining
