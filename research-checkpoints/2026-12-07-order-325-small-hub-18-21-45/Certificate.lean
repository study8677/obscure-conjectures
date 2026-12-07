import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 3 9 18 463 4 893 500 ∧
    traceRatio 3 13 21 46725 304 78927 38000 ∧
    traceRatio 5 11 45 25675 176 15577 4400 := by
  unfold traceRatio
  decide

theorem packingSum :
    (893 : Nat)*836+78927*11+15577*95 = 38682*80 ∧ 38682 > 6*5225 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSum
