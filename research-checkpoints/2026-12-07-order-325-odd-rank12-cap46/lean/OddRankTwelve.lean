import Lean

namespace OddRankTwelve

theorem edgeCases (e q : Nat) (total : e + q = 48)
    (degree : 2*e + q ≤ 72) (cross : q ≤ 28) (even : e % 2 = 0) :
    (e = 20 ∧ q = 28) ∨ (e = 22 ∧ q = 26) ∨ (e = 24 ∧ q = 24) := by omega

theorem onlyFullSlots (e : Nat) (candidates : e = 20 ∨ e = 22 ∨ e = 24)
    (slotCapacity : 36-e ≤ 2*(28-e)) : e = 20 := by omega

theorem triangleGap (w mixed pairs s : Nat) (a : 2*w = 128+s)
    (b : mixed + 2*s = 224) (c : pairs ≤ 48+s) :
    w+mixed+pairs < (684+20)/2 := by omega

#print axioms edgeCases
#print axioms onlyFullSlots
#print axioms triangleGap

end OddRankTwelve
