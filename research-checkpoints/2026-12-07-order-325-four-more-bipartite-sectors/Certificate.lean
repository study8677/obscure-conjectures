import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 12 5 14 24 2531 20 4183 2100 ∧
    lowerRatio 39 12 5 14 24 551 4 5111 2500 ∧
    lowerRatio 35 8 3 11 28 692 7 5081 2205 ∧
    lowerRatio 39 8 3 11 28 2384 21 6397 2625 ∧
    lowerRatio 35 3 1 15 32 4339 32 2997 1120 ∧
    lowerRatio 39 3 1 15 32 4815 32 10987 4000 ∧
    lowerRatio 35 45 14 13 45 215 2 143 42 ∧
    lowerRatio 39 45 14 13 45 1745 14 241 70 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
