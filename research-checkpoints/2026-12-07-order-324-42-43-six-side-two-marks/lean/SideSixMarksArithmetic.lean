import Init.Omega

namespace SideSixMarksArithmetic

theorem traceAffine (s : Int) (hs : 22 ≤ s)
    (h : 405 * (2*s+102) + 40*(324-5*(s+24)) ≤ 405*147) : False := by omega

theorem discardLargeXi (s : Int) (hs : 22 ≤ s) : 5 * (4*s+6) > 324 := by omega

theorem integerDotBudget : (0 : Nat) < 6 ∧ 6 < 36 := by decide

theorem twoNonleaves (s edges : Int) (hs : s ≤ 44) (hn : 130 ≤ edges) :
    s+5 < edges := by omega

theorem isolationBounds :
    (9*(3*28) : Nat) < 28^2 ∧
    9*(2*28+1) < (28-3)^2 ∧ 9*(28+4) < (28-6)^2 ∧ 18 < 28 := by decide

#print axioms traceAffine
#print axioms discardLargeXi
#print axioms integerDotBudget
#print axioms twoNonleaves
#print axioms isolationBounds
end SideSixMarksArithmetic
