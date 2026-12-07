import Std

theorem edgeLimit (n : Nat) (h : 3*n ≤ 48) : n ≤ 16 := by omega
theorem cannotHaveTwoPartners (x y : Nat) (hx : x ≤ 16) (hy : y ≤ 16) :
    x+y ≠ 58 := by omega
theorem remaining : (8 : Nat)-2=6 := by decide

#print axioms edgeLimit
#print axioms cannotHaveTwoPartners
#print axioms remaining
