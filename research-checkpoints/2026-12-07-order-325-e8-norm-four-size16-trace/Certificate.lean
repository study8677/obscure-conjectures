import Std

theorem traceArithmetic :
    (5040 : Nat)+10080+5040+3360 = 23520 ∧
    (2*140 : Int)-2*14=252 ∧
    (32+252-72 : Int)*5-72=988 ∧ (988 : Int)>6*125 := by decide

#print axioms traceArithmetic
