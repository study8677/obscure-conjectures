import Std

def lowerTraceNumerator (m : Int) : Int :=
  (2*m + (78-m) - 9*7)*5 - 36

theorem traceNumerators :
    lowerTraceNumerator 12 = 99 ∧ lowerTraceNumerator 16 = 119 := by decide

theorem countPartitions :
    (1840 : Nat) + 1440 = 3280 ∧ 12+5364=5376 ∧ (3 : Nat)^16 = 43046721 := by decide

#print axioms lowerTraceNumerator
#print axioms traceNumerators
#print axioms countPartitions
