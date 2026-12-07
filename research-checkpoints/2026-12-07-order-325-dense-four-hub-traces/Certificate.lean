import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 39 16 15 25 309043 2288 494737 240240 ∧
    lowerRatio 39 39 16 15 25 334497 2288 599699 286000 ∧
    lowerRatio 35 3 1 15 30 8907 64 5949 2240 ∧
    lowerRatio 39 3 1 15 30 9867 64 21879 8000 ∧
    lowerRatio 35 3 1 15 34 8457 64 18157 6720 ∧
    lowerRatio 39 3 1 15 34 9393 64 22069 8000 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
