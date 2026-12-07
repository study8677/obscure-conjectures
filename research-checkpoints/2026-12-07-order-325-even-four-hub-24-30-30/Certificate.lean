import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 4 6 24 471 5 1314 625 ∧
    traceRatio 4 11 30 72366 505 168516 63125 := by
  unfold traceRatio
  decide

theorem packingSum :
    (1314 : Nat)*101+2*168516 = 469746 ∧ 469746 > 6*63125 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
