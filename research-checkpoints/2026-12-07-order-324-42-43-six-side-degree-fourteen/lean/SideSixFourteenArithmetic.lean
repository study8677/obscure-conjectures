import Init.Omega

namespace SideSixFourteenArithmetic

theorem degreeCap (s : Int) (hs : 22 ≤ s) (k : Int) (hk : 15 ≤ k)
    (hm : (s-6)*(k-13) ≤ 30) : False := by
  have h₁ : 16 ≤ s-6 := by omega
  have h₂ : 2 ≤ k-13 := by omega
  have h₃ : (16 : Int)*2 ≤ (s-6)*(k-13) :=
    Int.mul_le_mul h₁ h₂ (by decide) (by omega)
  omega

theorem capTraceCorrection (v : Int) (hv : 28 ≤ v) :
    20*9*v+544*9-(288*v-240*(v-6)) < 29*9*v := by omega

theorem degreeFloor (s N : Int) (hs : 22 ≤ s) (hN : N ≤ 6*s) : 13*s-N > 136 := by omega

theorem minimumGroups (s maxGroup : Int) (hs : 22 ≤ s) (hm : maxGroup ≤ 13) :
    maxGroup < s := by omega

#print axioms degreeCap
#print axioms capTraceCorrection
#print axioms degreeFloor
#print axioms minimumGroups
end SideSixFourteenArithmetic
