import IndexedCount

namespace EquilateralChord.EquilateralIntersections
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R]

-- Coordinates (x,√3 y). The three normalized support equations are
-- x=a, -x+√3 y=2b and -x-√3 y=2c.
def U (b c : R) : R × R := (-(b+c),b-c)
def V (a c : R) : R × R := (a,-2*c-a)
def W (a b : R) : R × R := (a,2*b+a)
def squaredScaled (p q : R × R) : R := 3*(p.1-q.1)^2+(p.2-q.2)^2

theorem U_exact (b c : R) (p : R × R)
    (two : ∀ x : R, (2:R)*x=0→x=0) :
    p=U b c ↔ -p.1+p.2=2*b ∧ -p.1-p.2=2*c := by
  constructor
  · rintro rfl; simp only [U]; grind
  · rintro ⟨h,i⟩
    apply Prod.ext
    · have E := two (p.1+(b+c)) (by grind)
      change p.1=-(b+c)
      grind
    · have E := two (p.2-(b-c)) (by grind)
      change p.2=b-c
      grind

theorem V_exact (a c : R) (p : R × R) :
    p=V a c ↔ p.1=a ∧ -p.1-p.2=2*c := by
  rcases p with ⟨x,y⟩
  simp only [V,Prod.mk.injEq]
  grind

theorem W_exact (a b : R) (p : R × R) :
    p=W a b ↔ p.1=a ∧ -p.1+p.2=2*b := by
  rcases p with ⟨x,y⟩
  simp only [W,Prod.mk.injEq]
  grind

theorem equal_side_lengths (a b c : R) :
    squaredScaled (U b c) (V a c)=4*(a+b+c)^2 ∧
    squaredScaled (V a c) (W a b)=4*(a+b+c)^2 ∧
    squaredScaled (W a b) (U b c)=4*(a+b+c)^2 := by
  simp only [squaredScaled,U,V,W]
  grind

theorem distinct_of_nonconcurrent (a b c : R)
    (two : ∀ x : R, (2:R)*x=0→x=0) (n : a+b+c≠0) :
    U b c≠V a c ∧ V a c≠W a b ∧ W a b≠U b c := by
  refine ⟨?_,?_,?_⟩
  · intro eq
    have h := congrArg Prod.fst eq
    simp only [U,V] at h
    exact n (by grind)
  · intro eq
    have h := congrArg Prod.snd eq
    simp only [V,W] at h
    exact n (two _ (by grind))
  · intro eq
    have h := congrArg Prod.fst eq
    simp only [W,U] at h
    exact n (by grind)

end EquilateralChord.EquilateralIntersections
