import Lean
namespace RankElevenAxis

def axisBudget (M S t : Nat) : Prop :=
  650*M*t ≤ 1300*S + (M-S)*M*t*t + 325*79

theorem fixed35 (t : Nat) (candidates : t=1 ∨ t=3 ∨ t=5)
    (budget : axisBudget 35 30 t) : t=1 := by
  rcases candidates with rfl | rfl | rfl <;> simp [axisBudget] at budget ⊢

theorem fixed39 (t : Nat) (candidates : t=1 ∨ t=3 ∨ t=5)
    (budget : axisBudget 39 34 t) : t=1 := by
  rcases candidates with rfl | rfl | rfl <;> simp [axisBudget] at budget ⊢

theorem neg35 (b h : Nat) (positive : 1≤h)
    (budget : 650*35 + 2600*b + 975*h ≤ 1300*30 + 5*35) : b≤5 := by omega

theorem neg39 (b h : Nat) (positive : 1≤h)
    (budget : 650*39 + 2600*b + 975*h ≤ 1300*34 + 5*39) : b≤6 := by omega

theorem twoOthers (b overlap : Nat) (lowDegree : 32 ≤ 28+b)
    (uniqueMark : overlap≤1) : 2 ≤ b-overlap := by omega

#print axioms axisBudget
#print axioms fixed35
#print axioms fixed39
#print axioms neg35
#print axioms neg39
#print axioms twoOthers
end RankElevenAxis
