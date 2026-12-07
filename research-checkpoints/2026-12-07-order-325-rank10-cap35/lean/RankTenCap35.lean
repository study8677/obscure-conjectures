import Lean
namespace RankTenCap35

theorem splits (e q : Nat) (order : e+q=36) (axis : e≤14 ∧ q≤24 ∨ e≤20 ∧ q≤18)
    (even : e%2=0) : (e=14 ∧ q=22) ∨ (e=12 ∧ q=24) ∨
    (e=20 ∧ q=16) ∨ (e=18 ∧ q=18) := by omega

theorem contributionGap (M : Nat) (h : 35≤M) : 16+1+8+2 < M := by omega

theorem triangleGaps :
    (95+10+6*11+66 < 254) ∧ (95+10+6*15+120 < 352) ∧
    (241 < 253) ∧ (313 < 351) := by decide

#print axioms splits
#print axioms contributionGap
#print axioms triangleGaps
end RankTenCap35
