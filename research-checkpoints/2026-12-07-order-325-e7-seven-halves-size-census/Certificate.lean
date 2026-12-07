import Std

theorem traceArithmetic :
    ((2*13 : Int)*10 + 5*(39*7-2*13) - 10*(9*7) - 126) = 739 := by decide

theorem hubPrivateLeavesImpossible (a b c : Nat) (ha : a ≥ 3)
    (hb : b ≥ 3) (hc : c ≥ 3) : a+b+c ≠ 7 := by omega

#print axioms traceArithmetic
#print axioms hubPrivateLeavesImpossible
