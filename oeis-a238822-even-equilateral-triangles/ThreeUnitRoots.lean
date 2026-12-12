import UniformBlock

namespace EquilateralChord.ThreeUnitRoots
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

theorem three_unit_zero_pair (a b c a' b' c' : A)
    (ai : a*a'=1) (bi : b*b'=1) (ci : c*c'=1)
    (h : a+b+c=0) (hi : a'+b'+c'=0) :
    a^2+a*b+b^2=0 ∧ a^3=b^3 := by
  have e : a*b+a*c+b*c=(a*b*c)*(a'+b'+c') := by grind
  have q : a*b+a*c+b*c=0 := by rw [e,hi]; grind
  have sq : a^2+a*b+b^2=0 := by
    have ce : c= -(a+b) := by grind
    rw [ce] at q
    grind
  have w : a^3-b^3=(a-b)*(a^2+a*b+b^2) := by grind
  refine ⟨sq,?_⟩
  rw [sq] at w
  grind

theorem three_unit_zero_distinct (a b c a' b' c' : A)
    (ai : a*a'=1) (bi : b*b'=1) (ci : c*c'=1)
    (h : a+b+c=0) (hi : a'+b'+c'=0)
    (oneNZ : (1:A)≠0) (threeNZ : (3:A)≠0)
    (dom : ∀ x y : A,x*y=0→x=0∨y=0) : a≠b := by
  intro eq
  have q := (three_unit_zero_pair a b c a' b' c' ai bi ci h hi).1
  rw [eq] at q
  have e : (3:A)*(b*b)=0 := by grind
  rcases dom _ _ e with e|e
  · exact threeNZ e
  · have z : b=0 := (dom _ _ e).elim id id
    rw [z] at bi
    exact oneNZ (by grind)

end EquilateralChord.ThreeUnitRoots
