import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 4 4 16 86 1 239 125 ∧
    traceRatio 4 10 28 130 1 411 175 ∧
    traceRatio 5 11 40 13245 88 1829 550 := by
  unfold traceRatio
  decide

theorem packingSum :
    (239 : Nat)*154+411*110+1829*35 = 146031 ∧ 146031>6*19250 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
