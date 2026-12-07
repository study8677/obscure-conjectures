import Lean
namespace MissingTriangle
theorem cGaps : 135+40+60+21<257 ∧ 135+40+120+55<355 := by decide
theorem bCountGaps :
    95+120+13*5+17+9*6<352 ∧
    95+120+13*6+17+8*5<352 ∧
    95+120+13*7+17+7*3<352 ∧
    95+120+13*8+17+6*1<352 := by decide
theorem universalSigns :
    2*p≤8 → 2*p+2=8 → (p : Nat)=3 := by omega
theorem lastCase : 36+6*21+4*6+210-56<345 := by decide
#print axioms cGaps
#print axioms bCountGaps
#print axioms universalSigns
#print axioms lastCase
end MissingTriangle
