import Std

theorem independenceArithmetic (m : Nat) (bound : 12*m ≤ 320) : m ≤ 26 := by omega

theorem eigenValues :
    (7 : Int) - 2*0 = 7 ∧ -(7-2*1) = -5 ∧
    7-2*2 = 3 ∧ -(7-2*3) = -1 := by decide

#print axioms independenceArithmetic
#print axioms eigenValues
