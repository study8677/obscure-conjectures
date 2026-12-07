import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 4 8 24 251 2 649 250 ∧
    traceRatio 4 9 30 49248 403 129432 50375 ∧
    traceRatio 4 10 30 940 7 67 25 ∧
    traceRatio 3 10 20 1596 13 604 325 ∧
    traceRatio 4 10 32 31447 245 15942 6125 := by
  unfold traceRatio
  decide

theorem packingSums :
    (649 : Nat)*403+129432*2+67*4030 = 790421 ∧ 790421 > 6*100750 ∧
    (604 : Nat)*245+2*15942*13 = 562472 ∧ 562472 > 6*79625 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSums
