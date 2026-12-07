import Std

theorem numberNonstar (k h : Nat) (hm : 12*k≤h) (hh : h≤84) : k≤7 := by omega

theorem frameBound (n p m : Int) (lo : 0≤m) (hi : m≤n-p) :
    9*n+30*p≤9*n+25*m+30*p ∧ 9*n+25*m+30*p≤34*n+5*p := by omega

theorem catalogCount : (69 : Nat)+155+143=367 ∧ (143 : Nat)-143=0 := by decide

#print axioms numberNonstar
#print axioms frameBound
#print axioms catalogCount
