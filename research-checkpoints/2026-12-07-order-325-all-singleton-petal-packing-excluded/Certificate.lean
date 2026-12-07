import Std

theorem halfCounts (h a : Int) (hmin : 196 ≤ h) (charges : 2*a+h=378) :
    a-(241-h+21) ≥ 25 ∧ a-(241-h) ≥ 46 := by omega

theorem finiteBounds :
    (8*97 : Nat)>6*125 ∧ (6*12 : Nat)<84 ∧
    (25 : Nat)>6*4 ∧ (46 : Nat)>7*4 := by decide

#print axioms halfCounts
#print axioms finiteBounds
