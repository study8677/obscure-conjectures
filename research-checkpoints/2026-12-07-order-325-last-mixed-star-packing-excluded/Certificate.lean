import Std

theorem fourTripletBlocks (a b c d : Nat)
    (ha : 3*a ≤ 78) (hb : 3*b ≤ 78) (hc : 3*c ≤ 78) (hd : 3*d ≤ 78) :
    a+b+c+d ≤ 104 := by omega

theorem lowEdgeBalance (a b c e : Nat) (lo : 26*a ≤ 15*a+e)
    (hi : e ≤ 26*(b+c)) : 11*a ≤ 26*(b+c) := by omega

theorem localNumbers : (36 : Nat)-10=26 ∧ 3*(6-1)=15 ∧ 1-1=0 := by decide

#print axioms fourTripletBlocks
#print axioms lowEdgeBalance
#print axioms localNumbers
