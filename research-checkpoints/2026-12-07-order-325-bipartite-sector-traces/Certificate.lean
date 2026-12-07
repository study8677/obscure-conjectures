import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 8 5 9 16 397 5 216 175 ∧
    lowerRatio 39 8 5 9 16 429 5 776 625 ∧
    lowerRatio 35 33 14 13 27 121365 1078 77227 37730 ∧
    lowerRatio 39 33 14 13 27 132915 1078 279267 134750 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
