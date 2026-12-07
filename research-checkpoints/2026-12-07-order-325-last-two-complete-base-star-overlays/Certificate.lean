import Std

theorem activatedDegreeBounds (possible forced selfP selfF deg : Nat)
    (hp : deg+selfP ≤ possible) (hf : forced ≤ deg+selfF) :
    deg ≤ possible ∧ forced ≤ deg+selfF := by omega

theorem certificateCount : (13 : Nat)+8=21 ∧ (69 : Nat)-66-1-2=0 := by decide

#print axioms activatedDegreeBounds
#print axioms certificateCount
