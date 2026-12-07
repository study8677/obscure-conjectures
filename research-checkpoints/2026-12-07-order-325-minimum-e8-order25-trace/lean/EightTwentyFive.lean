import Lean
namespace EightTwentyFive
theorem sumLower (M s q : Nat) (hs : s+25=2*M) (deficit : 2*s≤q+10) :
    4*M≤50+q+10 := by omega
theorem row32 : (130*325-72*325-26*2*35)*105=262*21*325 := by decide
theorem row36 : (146*325-72*325-30*2*39)*125=334*25*325 := by decide
#print axioms sumLower
#print axioms row32
#print axioms row36
end EightTwentyFive
