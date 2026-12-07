import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 39 111 40 39 39 2486703 7400 392577 185000 ∧
    lowerRatio 39 168 25 49 84 109641 250 35343 6250 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
