import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 4 8 22 6191 48 15451 6000 ∧
    traceRatio 1 13 13 1573 14 1261 1750 := by
  unfold traceRatio
  decide

theorem packingSum :
    (97 : Nat)*168+2*1261*12+15451*7 = 154717 ∧ 154717>6*21000 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
