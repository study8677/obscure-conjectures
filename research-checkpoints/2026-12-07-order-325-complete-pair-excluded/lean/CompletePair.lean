import Lean
namespace CompletePair
theorem projectionGap : 19*19*3>5*127 := by decide
theorem triangleGaps :
    60+21+14*12+91<353 ∧ 60+36+12*14+66<354 := by decide
#print axioms projectionGap
#print axioms triangleGaps
end CompletePair
