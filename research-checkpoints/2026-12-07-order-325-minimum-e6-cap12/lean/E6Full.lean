import Lean
namespace E6Full
theorem universalCap (b : Nat) (sum : 0 < b → b ≤ 6) (notSix : b≠6) : b≤5 := by omega

theorem balancedCap (t : Nat) (cap : t≤6) (mixed : 2*t*t≤t*(6-t)) : t≤2 := by
  have cs : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem neighborGap : 5+5*2<33-10 ∧ 5+5*2<37-10 := by decide
#print axioms universalCap
#print axioms balancedCap
#print axioms neighborGap
end E6Full
