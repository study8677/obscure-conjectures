import Std

def lowerRatio (m cp cd r h ln ld tn td : Int) : Prop :=
  ((2*h - 9*r)*ld*cd*325 + ln*cd*325 - (m-9)*cp*m*ld)*td =
    (m-14)*ld*cd*325*tn

theorem traceValues :
    lowerRatio 35 9 4 11 23 1949 20 109 60 ∧
    lowerRatio 39 9 4 11 23 2169 20 947 500 ∧
    lowerRatio 35 33 14 13 25 125025 1078 228421 113190 ∧
    lowerRatio 39 33 14 13 25 136883 1078 277547 134750 ∧
    lowerRatio 35 39 16 15 27 300761 2288 499087 240240 ∧
    lowerRatio 39 39 16 15 27 325929 2288 602619 286000 := by
  unfold lowerRatio
  decide

#print axioms lowerRatio
#print axioms traceValues
