import Std

theorem activatedDegreeBounds (possible forced selfP selfF deg : Nat)
    (hp : deg+selfP ≤ possible) (hf : forced ≤ deg+selfF) :
    deg ≤ possible ∧ forced ≤ deg+selfF := by omega

theorem certificateCount : (1 : Nat)+2+1=4 ∧ (155 : Nat)-154-1=0 := by decide

#print axioms activatedDegreeBounds
#print axioms certificateCount
