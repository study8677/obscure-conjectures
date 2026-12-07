import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 4 1 15 58 533 4 687 140 ∧
    lowerRatio 39 4 1 15 58 637 4 2517 500 ∧
    lowerRatio 35 8 3 11 26 1123 11 7858 3465 ∧
    lowerRatio 39 8 3 11 26 3853 33 9926 4125 ∧
    lowerRatio 35 3 1 15 32 10197 76 20813 7980 ∧
    lowerRatio 39 3 1 15 32 11337 76 25601 9500 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
