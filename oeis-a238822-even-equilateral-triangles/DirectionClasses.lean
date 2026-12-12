import LiteralGeometry

namespace EquilateralChord.DirectionClasses
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open EvenChordGeometry NormalizeTriangle LiteralGeometry
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)

theorem side_inverse (a : ComplexPair R) (h : a≠0) : ∃ q : ComplexPair R,q*a=1 := by
  let r := norm a
  have nz : r≠0 := fun h' => h (zero_of_norm_zero _ h')
  refine ⟨real r⁻¹*conj a,?_⟩
  rw [Semiring.mul_assoc,show conj a*a=a*conj a by grind,mul_conj]
  have e : real r⁻¹*real r=real (r⁻¹*r) := by
    apply ComplexPair.ext <;> simp only [real_mul,re_real,im_real] <;> grind
  rw [e,show r⁻¹*r=1 by rw [CommSemiring.mul_comm,Field.mul_inv_cancel nz]]
  rfl

theorem phase_third_and_square :
    F.Z (8*(k:Int))=conj (F.Z (4*(k:Int))) ∧
    F.Z (4*(k:Int))+F.Z (8*(k:Int))= -1 ∧ 2*(F.Z (4*(k:Int))).re= -1 := by
  have ⟨re,_,_,co⟩ := unit_normal_components F.P k F.posK F.zero F.half F.add F.unit F.pos
  have H := normal_third F.P k 0 F.posK F.zero F.half F.add F.pos
  simp only [Int.natCast_zero,Int.zero_add] at H
  have z : circleZ F.P 0=(1:ComplexPair R) := by unfold circleZ; simp [F.zero]; rfl
  rw [z] at H
  exact ⟨co,by change circleZ F.P _+circleZ F.P _= -1; grind,re⟩

theorem normal_of_rotated (d u v w : ComplexPair R)
    (hd : d≠0) (hu : norm u=1) (hv : norm v=1) (hw : norm w=1)
    (h1 : dot d u=0) (h2 : dot (d*w) v=0) :
    v=u*w ∨ v= -(u*w) := by
  have hwr : w≠0 := by
    intro h
    rw [h] at hw
    change (0:R)*0+0*0=1 at hw
    grind
  have dwr : d*w≠0 := fun h=>(no_zero_divisors _ _ h).elim hd hwr
  have h3 : dot (d*w) (u*w)=0 := by
    rw [show d*w=w*d by grind,show u*w=w*u by grind,dot_rotate w d u hw,h1]
  exact normals_parallel (d*w) (u*w) v dwr (by rw [norm_prod,hu,hw,Semiring.mul_one]) hv h3 h2

theorem normal_labels_of_equal_sides (a b c : ComplexPair R) (i j l : Int)
    (d : b-a≠0) (hb : norm (c-a)=norm (b-a)) (hc : norm ((c-a)-(b-a))=norm (b-a))
    (A : dot (b-a) (F.Z i)=0)
    (B : dot (c-a) (F.Z j)=0)
    (C : dot (c-b) (F.Z l)=0) :
    (j%(6*(k:Int))=(i+4*k)%(6*(k:Int)) ∧ l%(6*(k:Int))=(i+8*k)%(6*(k:Int))) ∨
    (j%(6*(k:Int))=(i+8*k)%(6*(k:Int)) ∧ l%(6*(k:Int))=(i+4*k)%(6*(k:Int))) := by
  obtain ⟨q,qi⟩ := side_inverse (b-a) d
  have ⟨Co,Sum,Re⟩ := phase_third_and_square F
  let u := F.Z (4*(k:Int))
  let v := F.Z (8*(k:Int))
  have U : norm u=1 := F.Z_unit _
  have V : norm v=1 := F.Z_unit _
  have H := equilateral_side_ratio (b-a) (c-a) q u qi hb hc U Re
  have mk (j l : Int) (aStep bStep : Int)
      (eq1 : c-a=(b-a)*(-F.Z aStep)) (eq2 : c-b=(b-a)*F.Z bStep)
      (B : dot (c-a) (F.Z j)=0) (C : dot (c-b) (F.Z l)=0) :
      j%(6*(k:Int))=(i+aStep)%(6*(k:Int)) ∧ l%(6*(k:Int))=(i+bStep)%(6*(k:Int)) := by
    have B' : dot ((b-a)*F.Z aStep) (F.Z j)=0 := by
      rw [eq1] at B
      simp only [dot_formula,re_mul,im_mul] at B ⊢
      change _ = (0:R) at B
      have eR : (-F.Z aStep).re= -(F.Z aStep).re := rfl
      have eI : (-F.Z aStep).im= -(F.Z aStep).im := rfl
      rw [eR,eI] at B
      grind
    rw [eq2] at C
    have t1 := normal_of_rotated (b-a) (F.Z i) (F.Z j) (F.Z aStep) d
      (F.Z_unit _) (F.Z_unit _) (F.Z_unit _) A B'
    have t2 := normal_of_rotated (b-a) (F.Z i) (F.Z l) (F.Z bStep) d
      (F.Z_unit _) (F.Z_unit _) (F.Z_unit _) A C
    rw [←F.Z_add] at t1 t2
    exact ⟨(F.Z_eq_up_to_sign _ _).mp t1,(F.Z_eq_up_to_sign _ _).mp t2⟩
  rcases H with e|e
  · exact Or.inl (mk j l (4*k) (8*k) e (by change c-b=(b-a)*v; grind) B C)
  · rw [←Co] at e
    exact Or.inr (mk j l (8*k) (4*k) e (by change c-b=(b-a)*u; grind) B C)

end EquilateralChord.DirectionClasses
