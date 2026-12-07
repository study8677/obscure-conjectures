import Lean
namespace TenWide
theorem largeHubBudget (s b : Nat) (large : s≥11) (small : b≤14) :
    s+9*(b-s+1)<84 ∨ s>15 := by omega

theorem blockBudget (b l : Nat) (bCases : b=12 ∨ b=14)
    (sum : 84≤63+2*l+3*(b-9)) : 3≤l ∧ b-9<7 := by omega

theorem finalCap (m : Nat) (even : m%2=0) (small : m<84) : m≤82 := by omega

#print axioms largeHubBudget
#print axioms blockBudget
#print axioms finalCap
end TenWide
