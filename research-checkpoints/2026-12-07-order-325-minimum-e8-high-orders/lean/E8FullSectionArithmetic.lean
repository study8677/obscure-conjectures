import Init.Omega
namespace E8FullSectionArithmetic

theorem rankArithmetic : 18^2=6*18+8*27 ∧ 54=18+6*6 := by decide
theorem budget (M t s n : Int) (hs : s=2*M-28) (hn : n=28*(M-2)-336-t)
    (hb : 14*s≤n) (ht : 0≤t) : t=0 := by omega

#print axioms rankArithmetic
#print axioms budget
end E8FullSectionArithmetic
