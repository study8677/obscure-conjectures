import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 9 4 11 21 1213 12 2267 1260 ∧
    lowerRatio 39 9 4 11 21 1345 12 2819 1500 ∧
    lowerRatio 35 3 1 15 28 1143 8 317 120 ∧
    lowerRatio 39 3 1 15 28 1263 8 2723 1000 ∧
    lowerRatio 35 35 12 11 35 391 4 727 252 ∧
    lowerRatio 39 35 12 11 35 1393 12 919 300 ∧
    lowerRatio 35 63 16 15 57 2147 16 8173 1680 ∧
    lowerRatio 39 63 16 15 57 2555 16 9961 2000 := by
  unfold lowerRatio
  decide

theorem packingMargins :
    (22997 : Nat)>6*3000 ∧ (90679 : Nat)>6*14000 := by decide

#print axioms packingMargins
#print axioms lowerRatio
#print axioms traceValues
