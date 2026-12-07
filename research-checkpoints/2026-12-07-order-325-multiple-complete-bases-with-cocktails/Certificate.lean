import Std

theorem frameBounds (n p t : Int) (lo : 0≤t) (hi : t≤n-p) :
    9*n+30*p≤9*n+25*t+30*p ∧ 9*n+25*t+30*p≤34*n+5*p := by omega

theorem counts : (514 : Nat)+117+4=635 ∧ (635 : Nat)-635=0 := by decide

#print axioms frameBounds
#print axioms counts
