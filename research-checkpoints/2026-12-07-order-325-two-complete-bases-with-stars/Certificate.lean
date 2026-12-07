import Std

theorem frameBounds (n p m : Int) (lo : 0≤m) (hi : m≤n-p) :
  9*n+30*p≤9*n+25*m+30*p ∧ 9*n+25*m+30*p≤34*n+5*p := by omega

theorem scalarCounts : (155 : Nat)-154=1 ∧ (2*8+2*8+4*13 : Nat)=84 := by decide

#print axioms frameBounds
#print axioms scalarCounts
