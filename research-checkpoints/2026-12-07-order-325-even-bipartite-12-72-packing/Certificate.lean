import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 3 2 7 12 135 2 81 70 ∧
    lowerRatio 39 3 2 7 12 593 8 1189 1000 ∧
    lowerRatio 35 9 2 17 72 285 2 403 70 ∧
    lowerRatio 39 9 2 17 72 345 2 1473 250 := by
  unfold lowerRatio
  decide

theorem noPacking : 1189 + 4*1473 > (6 : Int)*1000 := by decide

#print axioms noPacking
#print axioms lowerRatio
#print axioms traceValues
