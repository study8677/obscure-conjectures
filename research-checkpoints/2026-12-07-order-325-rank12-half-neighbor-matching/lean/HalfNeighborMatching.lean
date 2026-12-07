import Lean
namespace HalfNeighborMatching

theorem no36 (e low d l : Nat) (slots : e+low ≤ 28+d+l)
    (matchings : d ≤ 3) (leaves : l ≤ 4) : e+low < 36 := by omega

theorem possible40 (d l f q e : Nat) (need : 4 ≤ d+l) (dCap : d ≤ 3)
    (leafCap : l ≤ 4) (distinctPairs : d ≤ f*(f-1)/2)
    (edgeCap : e+d ≤ 28) (leafCut : q+6*l ≤ 28)
    (crossCap : q+7*l+(4-l)*f ≤ 32)
    (eqEven : e % 2 = 0) (qEven : q % 2 = 0) (large : 40 ≤ e+q) :
    l=1 ∧ d=3 ∧ f=3 ∧ q=16 ∧ e=24 := by
  have lCases : l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
  have less : f < 3 → f=0 ∨ f=1 ∨ f=2 := by omega
  rcases lCases with rfl | rfl | rfl | rfl
  · have hf : 3 ≤ f := by
      by_cases h : f < 3
      · rcases less h with rfl | rfl | rfl <;> simp_all <;> omega
      · omega
    simp at crossCap
    omega
  · have hf : 3 ≤ f := by
      by_cases h : f < 3
      · rcases less h with rfl | rfl | rfl <;> simp_all <;> omega
      · omega
    simp at crossCap
    omega
  · have hf : 2 ≤ f := by
      by_cases h : f < 2
      · have hc : f=0 ∨ f=1 := by omega
        rcases hc with rfl | rfl <;> simp_all <;> omega
      · omega
    simp at crossCap
    omega
  · omega

#print axioms no36
#print axioms possible40
end HalfNeighborMatching
