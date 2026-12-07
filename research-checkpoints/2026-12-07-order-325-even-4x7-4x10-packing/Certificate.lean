import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 4 7 24 102 1 2796 1375 ∧
    traceRatio 4 10 30 124 1 397 175 := by
  unfold traceRatio
  decide

theorem packingSum :
    (2796 : Nat)*7+2*397*55 = 63242 ∧ 63242 > 6*9625 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
