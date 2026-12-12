import SupportGeometry

namespace A238822.EquilateralFrame

open Lean.Grind Std A401089 A401089.ComplexPair
open A401089.SupportGeometry A401089.SupportFourier
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def point₀ (b v w : R) : ComplexPair R :=
  ⟨-(v+w),(v-w)/(2*b)⟩

def point₁ (b u w : R) : ComplexPair R :=
  ⟨u,(-u-2*w)/(2*b)⟩

def point₂ (b u v : R) : ComplexPair R :=
  ⟨u,(u+2*v)/(2*b)⟩

def unit₀ : ComplexPair R := ⟨1,0⟩
def unit₁ (b : R) : ComplexPair R := ⟨-(1/2),b⟩
def unit₂ (b : R) : ComplexPair R := ⟨-(1/2),-b⟩

theorem double_height_ne {b : R} (hb : b ≠ 0) : 2*b ≠ 0 := by grind

theorem twice_height_div {b : R} (hb : b ≠ 0) (x : R) :
    (2*b)*(x/(2*b)) = x := by
  have hz := double_height_ne hb
  grind [Field.div_eq_mul_inv, Field.mul_inv_cancel]

theorem incidences {b : R} (hb : b ≠ 0) (u v w : R) :
    dot (point₀ b v w) (unit₁ b) = v ∧
    dot (point₀ b v w) (unit₂ b) = w ∧
    dot (point₁ b u w) unit₀ = u ∧
    dot (point₁ b u w) (unit₂ b) = w ∧
    dot (point₂ b u v) unit₀ = u ∧
    dot (point₂ b u v) (unit₁ b) = v := by
  have h1 := twice_height_div hb (v-w)
  have h2 := twice_height_div hb (-u-2*w)
  have h3 := twice_height_div hb (u+2*v)
  have h4 : (2:R)*(1/2)=1 := by grind [Field.div_eq_mul_inv, Field.mul_inv_cancel]
  unfold point₀ point₁ point₂ unit₀ unit₁ unit₂ dot
  simp only [re_mul, re_conj, im_conj]
  grind

def sqDist (a b : ComplexPair R) : R := norm (a-b)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_components (p : ComplexPair R) : norm p = p.re*p.re + p.im*p.im := rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem scaled_sqDist (d : R) (a b : ComplexPair R) :
    (d*d)*sqDist a b =
      (d*(a.re-b.re))*(d*(a.re-b.re)) + (d*(a.im-b.im))*(d*(a.im-b.im)) := by
  unfold sqDist
  simp only [norm_components, re_sub, im_sub]
  grind

theorem scaled_lengths {b : R} (hb : b ≠ 0) (hb2 : (2*b)*(2*b)=3) (u v w : R) :
    let a := point₀ b v w
    let c := point₁ b u w
    let d := point₂ b u v
    let s := u+v+w
    ((2*b)*(2*b))*sqDist a c = 4*s*s ∧
    ((2*b)*(2*b))*sqDist c d = 4*s*s ∧
    ((2*b)*(2*b))*sqDist d a = 4*s*s := by
  dsimp only
  simp only [scaled_sqDist, point₀, point₁, point₂]
  have h1 := twice_height_div hb (v-w)
  have h2 := twice_height_div hb (-u-2*w)
  have h3 := twice_height_div hb (u+2*v)
  have hd (x y : R) : (2*b)*(x-y) = (2*b)*x - (2*b)*y := by grind
  rw [hd ((v-w)/(2*b)) ((-u-2*w)/(2*b)),
      hd ((-u-2*w)/(2*b)) ((u+2*v)/(2*b)),
      hd ((u+2*v)/(2*b)) ((v-w)/(2*b)), h1,h2,h3]
  have hsc (x : R) : (2*b*x)*(2*b*x) = 3*x*x := by
    calc
      (2*b*x)*(2*b*x) = ((2*b)*(2*b))*x*x := by grind
      _ = _ := by rw [hb2]
  rw [hsc, hsc, hsc]
  grind

def Equilateral (a c d : ComplexPair R) : Prop :=
  a ≠ c ∧ sqDist a c = sqDist c d ∧ sqDist c d = sqDist d a

theorem frame_equilateral_iff {b : R} (hb : b ≠ 0) (hb2 : (2*b)*(2*b)=3) (u v w : R) :
    Equilateral (point₀ b v w) (point₁ b u w) (point₂ b u v) ↔ u+v+w ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := scaled_lengths hb hb2 u v w
  have hthree : (3:R) ≠ 0 := by grind
  rw [hb2] at h1 h2 h3
  constructor
  · intro ⟨hac,_,_⟩ hz
    rw [hz] at h1
    have hn : sqDist (point₀ b v w) (point₁ b u w) = 0 := by grind
    have he := zero_of_norm_zero _ hn
    exact hac (by grind)
  · intro hs
    refine ⟨?_, by grind, by grind⟩
    intro he
    rw [he] at h1
    have hz : sqDist (point₁ b u w) (point₁ b u w) = 0 := by
      simp only [sqDist, norm_components, re_sub, im_sub]
      grind
    rw [hz] at h1
    exact hs (by grind)

end A238822.EquilateralFrame
