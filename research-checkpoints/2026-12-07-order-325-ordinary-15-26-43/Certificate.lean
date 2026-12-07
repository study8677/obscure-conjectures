import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 3 5 15 657 8 339 200 ∧
    traceRatio 4 12 26 5139 32 10687 4000 ∧
    traceRatio 5 11 43 236975 1584 139757 39600 := by
  unfold traceRatio
  decide

theorem packingSum :
    (339 : Nat)*1980+10687*99+139757*10 = 3126803 ∧ 3126803>6*396000 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
