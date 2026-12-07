import Lean
namespace RankTwelveCap

def chooseTwo (n : Nat) : Nat := n * (n - 1) / 2

theorem dense (M t h : Nat) (budget : M ≤ 12) (triple : t ≤ 4)
    (rectangles : 4*h ≤ 2*M + t) : h < 8 := by omega

theorem denseWithLeaf (M t h l : Nat) (budget : M ≤ 12)
    (triple : t ≤ 2) (leaf : l ≤ 1) (rectangles : 4*h ≤ 2*M + t) :
    h+l < 8 := by omega

theorem sparse (q k h l : Nat) (even : q % 2 = 0) (small : q ≤ 18)
    (degreeGap : 12 + 2*k ≤ q) (leafGap : q+6*l ≤ 28)
    (pairCap : h ≤ 2*chooseTwo k) : h+l < 8 := by
  have kk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases kk with rfl | rfl | rfl | rfl <;>
    simp [chooseTwo] at pairCap <;> omega

#print axioms chooseTwo
#print axioms dense
#print axioms denseWithLeaf
#print axioms sparse
end RankTwelveCap
