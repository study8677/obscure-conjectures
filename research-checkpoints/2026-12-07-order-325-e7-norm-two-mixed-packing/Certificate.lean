import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 5 10 40 418 3 244 75 ∧
    traceRatio 4 12 28 627 4 1339 500 := by
  unfold traceRatio
  decide

theorem e7TraceAndPacking :
    (2*16+62-9*7 : Int)*5-36 = 119 ∧
    ((119 : Nat)*12+244*20+1339*3 = 413*25) ∧
    413 > 6*60 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms e7TraceAndPacking
