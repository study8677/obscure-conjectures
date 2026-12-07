import Lean
namespace LeafMarkBudget
theorem noThreeNegative (v : Nat) (hv : 18≤v) : 15*v<9*(2*v-4) := by omega
theorem minAtFive (V c d : Int) (hV : 5≤V) (hd : 0≤d) (hc : d≤c) :
    5*c+4*d ≤ c*V + d*max 0 (9-V) := by
  by_cases h : V≤9
  · rw [Int.max_eq_right (by omega : 0≤9-V)]
    have hh := Int.mul_nonneg (show 0≤V-5 by omega) (show 0≤c-d by omega)
    grind
  · rw [Int.max_eq_left (by omega : 9-V≤0), Int.mul_zero, Int.add_zero]
    have hh := Int.mul_nonneg (show 0≤V-9 by omega) (show 0≤c by omega)
    grind
theorem profileGap : 2*241 < 6*39+5*(70-6)-2*84+4*57 := by decide

#print axioms noThreeNegative
#print axioms minAtFive
#print axioms profileGap
end LeafMarkBudget
