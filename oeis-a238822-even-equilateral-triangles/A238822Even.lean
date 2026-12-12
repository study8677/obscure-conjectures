import LiteralCount

namespace EquilateralChord.A238822Even
open Lean.Grind Std A401089 RationalCauchy ComplexPair SupportGeometry LiteralGeometry LiteralCount
variable {k : Nat}

theorem literal_segment_equivalence (F : FinePhase Completion k) (a b : ComplexPair Completion) :
    F.RawEdge a b ↔ ∃ i j : Int, 0≤i ∧ i<j ∧ j<6*(k:Int) ∧
      ∀ t : Completion, 0≤t → t≤1 → onSegment (F.Z (2*i)) (F.Z (2*j)) (affine t a b) := by
  have z : affine (0:Completion) a b=a := by
    unfold affine
    apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind
  have o : affine (1:Completion) a b=b := by
    unfold affine
    apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind
  constructor
  · rintro ⟨i,j,h0,h1,h2,ha,hb⟩
    exact ⟨i,j,h0,h1,h2,fun t ht hs=>segment_convex _ _ _ _ _ ht hs ha hb⟩
  · rintro ⟨i,j,h0,h1,h2,h⟩
    have ha := h 0 (by grind) (by grind)
    have hb := h 1 (by grind) (by grind)
    rw [z] at ha
    rw [o] at hb
    exact ⟨i,j,h0,h1,h2,ha,hb⟩

def formula (n : Nat) : Int :=
  let m := (n:Int)
  (m^4+3*m^3-6*m^2+6*m)/2 - (if n%10=0 then 6*m else 0)

theorem cube_ge (k : Nat) (hk : 0<k) : 18*k+7≤(2*k+1)^3 := by
  have A : (1:Nat)≤k*k := by
    have h := Nat.mul_le_mul_left k (show 1≤k by omega)
    omega
  have b : 26≤8*(k*k)+12*k+6 := by omega
  have C := Nat.mul_le_mul_right k b
  have X : (2*k+1)^3=(8*(k*k)+12*k+6)*k+1 := by grind
  rw [X]
  omega

theorem collapse_formula (k : Nat) (hk : 0<k) :
    ((k*((2*k+1)^3-(18*k-5+(if k%5=0 then 12 else 0))):Nat):Int)=formula (2*k) := by
  have C := cube_ge k hk
  have n : (2*k)%10=0 ↔ k%5=0 := by omega
  unfold formula
  simp only [n]
  have L : 5≤18*k := by omega
  have D : (18*k-5+(if k%5=0 then 12 else 0))≤(2*k+1)^3 := by
    by_cases f : k%5=0 <;> simp [f] <;> omega
  push_cast [Int.natCast_sub D,Int.natCast_sub L]
  let m := (k:Int)
  have H : (2*m)^4+3*(2*m)^3-6*(2*m)^2+6*(2*m)=
      2*(m*((2*m+1)^3-(18*m-5))) := by grind
  change m*((2*m+1)^3-(18*m-5+(↑(if k%5=0 then (12:Nat) else 0):Int))) =
    ((2*m)^4+3*(2*m)^3-6*(2*m)^2+6*(2*m))/2-
      (if k%5=0 then 6*(2*m) else 0)
  have hl (j : Int) : (2*j)/2=j := by omega
  rw [H,hl]
  by_cases f : k%5=0 <;> simp [f] <;> grind

/-- For every positive even n=2k, the constructed regular 3n-gon has
exactly the displayed number of distinct equilateral triangle vertex
sets; all sides are contained in original finite side or diagonal
segments. No numerical trigonometry or Mathlib is used. -/
theorem a238822_even (k : Nat) (hk : 0<k) :
    ∃ F : FinePhase Completion k, ∃ L : List (VertexSet Completion),
      L.Nodup ∧ (∀ S, S∈L ↔ IsTriangleSet F S) ∧ (L.length:Int)=formula (2*k) := by
  obtain ⟨P,Z,H,A,U,S,_,_⟩ :=
    CirclePolynomials.exists_primitive_ordered_phase (12*k) (by omega)
  push_cast at H S
  let F : FinePhase Completion k := ⟨P,hk,Z,H,A,U,S⟩
  refine ⟨F,triangleSets F PhasePolynomial.cauchy_complex_int_nonzero,
    triangleSets_nodup F _,triangleSets_exact F _,?_⟩
  rw [triangleSets_length]
  exact collapse_formula k hk

end EquilateralChord.A238822Even
