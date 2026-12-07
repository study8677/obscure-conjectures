import Init.Omega
namespace TwoHubArithmetic

theorem degree36 : (2 : Nat)*36<9*36-94 := by decide

theorem oneModeCap (h l : Nat) (hh : h≤35) (hl : l≤8) : h+l≤43 := by omega

theorem twoModeCap (h l : Nat) (hh : h≤35) (hl : l≤35) : h+l≤70 := by omega

theorem rankBudget (r₁ r₂ r₃ : Nat) (h₁ : r₁≥34) (h₂ : r₂≥34)
    (h₃ : r₃≥34) : r₁+r₂+r₃>81 := by omega

theorem globalBudget : (36 : Nat)*1000000/5=7200000 := by decide

#print axioms degree36
#print axioms oneModeCap
#print axioms twoModeCap
#print axioms rankBudget
#print axioms globalBudget
end TwoHubArithmetic
