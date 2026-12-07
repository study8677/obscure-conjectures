import Init.Omega

namespace LineRankArithmetic

theorem spectral_rank : (324 : Nat) - 296 = 28 ∧ 1+3+24=28 := by decide

theorem high_lower (d outside : Int) (h : d + outside = 79) (bound : outside ≤ 24) :
    55 ≤ d := by omega

theorem component_order (d v : Int) (hd : 55 ≤ d) (hs : d < v) :
    36 < v := by omega

theorem ordinary_bound (R v d₁ d₂ : Int) (hv : v-1≤R)
    (h₁ : d₁≤v-1) (h₂ : d₂≤v-1) :
    d₁+d₂-2≤2*R-2 := by omega

theorem ordinary_with_petals_bound (R v a d₁ d₂ a₁ a₂ : Int) (hv : v+a≤R)
    (h₁ : d₁≤v-1) (h₂ : d₂≤v-1) (ha : a₁+a₂≤a) :
    d₁+d₂-2+2*(a₁+a₂)≤2*R-4 := by omega

theorem petal_bound (R v a d a₁ : Int) (hv : v+a≤R) (hv' : 1≤v)
    (hd : d≤v-1) (ha : a₁≤a) :
    d+2*(a₁-1)≤2*R-4 := by omega

theorem final_degree_contradiction (R d : Int) (hr : R≤28)
    (high : 55≤d) (line : d≤2*R-2) : False := by omega

#print axioms spectral_rank
#print axioms high_lower
#print axioms component_order
#print axioms ordinary_bound
#print axioms ordinary_with_petals_bound
#print axioms petal_bound
#print axioms final_degree_contradiction
end LineRankArithmetic
