import Std

theorem highCountInWindow (a b : Nat) (h : a+b-2 ≥ 6) : 8 ≤ a+b := by omega

theorem commonDirectionScalars (n p t : Int) (lo : 0 ≤ t) (hi : t ≤ n-p) :
    9*n+30*p ≤ 9*n+25*t+30*p ∧
      9*n+25*t+30*p ≤ 34*n+5*p := by omega

theorem remaining : (69 : Nat)-66-1=2 ∧ 3*9+7+11+3*13=84 ∧ 4*8+4*13=84 := by decide

#print axioms highCountInWindow
#print axioms commonDirectionScalars
#print axioms remaining
