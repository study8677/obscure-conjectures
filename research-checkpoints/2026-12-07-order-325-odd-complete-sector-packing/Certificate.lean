import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 21 10 9 21 807 10 597 350 ∧
    lowerRatio 39 21 10 9 21 183 2 2247 1250 ∧
    lowerRatio 35 63 16 15 63 2001 16 2801 560 ∧
    lowerRatio 39 63 16 15 63 2379 16 10041 2000 ∧
    lowerRatio 35 33 14 13 23 128839 1078 225931 113190 ∧
    lowerRatio 39 33 14 13 23 140851 1078 275827 134750 := by
  unfold lowerRatio
  decide

theorem noPair : 2247 * 2000 + 10041 * 1250 > (6 : Int) * 1250 * 2000 := by decide

#print axioms noPair
#print axioms lowerRatio
#print axioms traceValues
