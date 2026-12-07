import Lean
namespace RankNineCap
theorem parityCap (m : Nat) (even : m%2=0) (cap : m≤36)
    (x : m≠32) (y : m≠34) (z : m≠36) : m≤30 := by omega

theorem triangleGaps :
    244<258 ∧ 294<356 ∧ 200<260 ∧ 334<358 ∧
    253<256 ∧ 326<354 ∧ 254<257 ∧ 298<355 ∧ 253<254 ∧ 333<352 := by decide

theorem residualGap : 4*325-9*39 < 27*39 := by decide

#print axioms parityCap
#print axioms triangleGaps
#print axioms residualGap
end RankNineCap
