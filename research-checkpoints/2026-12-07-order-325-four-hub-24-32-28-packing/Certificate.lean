import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 8 3 11 24 2230 21 5011 2205 ∧
    lowerRatio 39 8 3 11 24 846 7 2109 875 ∧
    lowerRatio 35 36 13 12 32 298274 2925 146894 61425 ∧
    lowerRatio 39 36 13 12 32 340466 2925 182606 73125 ∧
    lowerRatio 35 20 7 13 28 4304 35 1889 735 ∧
    lowerRatio 39 20 7 13 28 4824 35 2329 875 := by
  unfold lowerRatio
  decide

theorem packingMargin : (553496 : Nat)>6*73125 := by decide

#print axioms packingMargin
#print axioms lowerRatio
#print axioms traceValues
