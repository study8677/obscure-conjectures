import Init.Omega

namespace OutsideBudgetArithmetic

theorem rankBudget (v r : Nat) (hv : 27≤v) (h : v-1+r≤49) :
    r≤50-v ∧ r≤23 := by omega

theorem rankBudgetWithExtra (v r : Nat) (h : v+r≤49) :
    r≤49-v := by omega

theorem exceptionalRankAtMostSeven (r n : Nat) (hr : r≤7)
    (hsize : 2*n≤r*(r+1)) : n≤28 := by
  have hm : r*(r+1)≤7*8 :=
    Nat.mul_le_mul hr (by omega)
  omega

theorem evenDegreeCap (p : Nat) (d cap : Nat)
    (hd : d≤cap) (hpar : d%2=p) : d≤cap-(cap-p)%2 := by omega

#print axioms rankBudget
#print axioms rankBudgetWithExtra
#print axioms exceptionalRankAtMostSeven
#print axioms evenDegreeCap
end OutsideBudgetArithmetic
