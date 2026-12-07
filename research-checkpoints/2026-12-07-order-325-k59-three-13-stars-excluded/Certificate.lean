import Std

theorem neighborLimit (a b c d : Nat)
    (ha : a ≤ 15) (hb : b ≤ 6) (hc : c ≤ 1) (hd : d ≤ 1) :
    a+b+c+d < 26 := by omega

theorem connectorArithmetic :
    (6*37+96 : Nat)>7*37 ∧ (6*37+216 : Nat)>7*37 := by decide

theorem separationMargin :
    (39*45-45*14 : Int)=9*125 ∧ (39*39-39*14 : Int)=13*75 ∧
    (-2*241+125+75+16+288 : Int)=22 := by decide

#print axioms neighborLimit
#print axioms connectorArithmetic
#print axioms separationMargin
