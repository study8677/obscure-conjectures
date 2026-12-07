import Std

theorem uniqueExterior (z : Int)
    (lo : -1 ≤ 3*z+1) (hi : 3*z+1 ≤ 1) : z = 0 := by omega

theorem packingCap (n : Nat) (h : 3*n ≤ 55) : n ≤ 18 := by omega

theorem comparison :
    (2*18 : Nat) < 45 ∧ 3*18 < 71 ∧ 3*18 < 56 ∧
    3*18 < 57 ∧ 2*18 < 41 := by decide

#print axioms uniqueExterior
#print axioms packingCap
#print axioms comparison
