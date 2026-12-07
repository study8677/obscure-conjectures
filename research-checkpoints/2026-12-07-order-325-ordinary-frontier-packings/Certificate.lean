import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 33 14 13 22 1693 14 2893 1470 ∧
    lowerRatio 39 33 14 13 22 1849 14 3541 1750 ∧
    lowerRatio 35 44 15 14 32 9346 75 272 105 ∧
    lowerRatio 39 44 15 14 32 10466 75 5024 1875 ∧
    lowerRatio 35 3 1 15 30 3861 28 2543 980 ∧
    lowerRatio 39 3 1 15 30 4281 28 9393 3500 ∧
    lowerRatio 35 63 16 15 59 6289 48 24719 5040 ∧
    lowerRatio 39 63 16 15 59 7489 48 29963 6000 ∧
    lowerRatio 35 11 12 11 11 1133 12 99 140 ∧
    lowerRatio 39 11 12 11 11 1177 12 1067 1500 := by
  unfold lowerRatio
  decide

theorem noPackings : (387797 : Nat) > 6*52500 ∧ (38887 : Nat) > 6*6000 := by decide

#print axioms noPackings
#print axioms lowerRatio
#print axioms traceValues
