import Std

def traceRatio (a b h lN lD tN tD : Int) : Prop :=
  ((2*h - 9*(a+b-1))*lD*(a+b)*325 + lN*(a+b)*325 - 30*a*b*39*lD)*tD =
    25*lD*(a+b)*325*tN

theorem traceValues :
    traceRatio 3 7 17 2951 30 6571 3750 ∧
    traceRatio 4 12 26 10341 64 21689 8000 ∧
    traceRatio 5 9 41 5531 42 143 42 ∧
    traceRatio 3 9 19 2313 20 931 500 ∧
    traceRatio 3 37 39 2487813 7400 393687 185000 := by
  unfold traceRatio
  decide

theorem packingSums :
    (6571 : Nat)*224+21689*105+143*20000 = 3*2203083 ∧
    2203083 > 6*280000 ∧
    (931 : Nat)*2960+21689*185+393687*8 = 9917721 ∧
    9917721 > 6*1480000 := by decide

#print axioms traceRatio
#print axioms traceValues
#print axioms packingSums
