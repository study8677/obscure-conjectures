import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 9 4 11 27 363 4 263 140 ∧
    lowerRatio 39 9 4 11 27 405 4 963 500 ∧
    lowerRatio 35 33 14 13 21 85473 700 9451 4900 ∧
    lowerRatio 39 33 14 13 21 93237 700 4971 2500 ∧
    lowerRatio 35 39 16 15 23 317325 2288 490387 240240 ∧
    lowerRatio 39 39 16 15 23 343065 2288 596779 286000 ∧
    lowerRatio 39 13 14 13 13 1573 14 1261 1750 := by
  unfold lowerRatio
  decide

theorem packingGap : (67283329 : Nat)>6*10010000 := by decide

#print axioms packingGap
#print axioms lowerRatio
#print axioms traceValues
