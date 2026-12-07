import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValue : traceRatio 4 11 28 2204 15 4978 1875 := by
  unfold traceRatio
  decide

theorem packingSum :
    (2 : Nat)*4978+2*97*15 = 12866 ∧ 12866 > 6*1875 := by decide

#print axioms traceRatio
#print axioms traceValue
#print axioms packingSum
