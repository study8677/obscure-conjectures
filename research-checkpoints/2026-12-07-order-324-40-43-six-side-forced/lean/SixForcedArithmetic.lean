import Init.Omega
namespace SixForcedArithmetic

theorem costs (s : Nat) (h : 35≤s ∧ s≤40) :
    4*3*(s+2)>9*(s+5) ∧ 9*(89*(s+5)-100*s)<125*(s+5) := by omega

theorem exactOrders (a b : Nat) (ha : a≤175) (hb : b≤55) (ht : a+b=230) :
    a=175 ∧ b=55 := by omega

theorem atleastSix (t p : Nat) (ht : t≤5) (hp : p≤t) :
    35*p+8*(t-p)≤175 := by omega

#print axioms costs
#print axioms exactOrders
#print axioms atleastSix
end SixForcedArithmetic
