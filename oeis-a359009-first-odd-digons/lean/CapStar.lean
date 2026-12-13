import CapRun

namespace A359009.CapStar
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords SupportGeometry
open A359009.RadicalPower A359009.ChordSeparation CapAlgebra
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_affine_q (C a b : ComplexPair R) (t : R) :
    norm (affine t a b-C) = (1-t)*(1-t)*norm (a-C)+t*t*norm (b-C)+
      2*(1-t)*t*dot (a-C) (b-C) := by
  simp only [affine,norm,OrderedCircle.normSq,re_add,im_add,re_sub,im_sub,real_mul,dot_formula]
  grind

theorem small_segment (C a b : ComplexPair R) (r t : R)
    (X : norm (a-C)<r) (Y : norm (b-C)≤r) (T0 : 0≤t) (T1 : t<1) :
    norm (affine t a b-C)<r := by
  rw [affine_norm]
  have T : 0<1-t := by grind
  have Q : 0≤norm (b-a) := by
    unfold norm OrderedCircle.normSq
    have H := sq_nonneg (a:=(b-a).re)
    have K := sq_nonneg (a:=(b-a).im)
    rw [Semiring.pow_two] at H K
    grind
  have A := mul_lt_mul_of_pos_left X T
  have B := mul_le_mul_of_nonneg_left Y T0
  have D := mul_nonneg (mul_nonneg T0 (Std.le_of_lt T)) Q
  grind

theorem outside_segment (C a b : ComplexPair R) (r t : R)
    (X : r<norm (a-C)) (Y : r≤norm (b-C)) (Q : r<dot (a-C) (b-C))
    (T0 : 0≤t) (T1 : t<1) : r<norm (affine t a b-C) := by
  rw [norm_affine_q]
  have T : 0<1-t := by grind
  have U := mul_pos T T
  have P := mul_nonneg T0 T0
  have V : 0≤2*(1-t)*t := mul_nonneg (mul_nonneg (by grind) (Std.le_of_lt T)) T0
  have A := mul_lt_mul_of_pos_left X U
  have B := mul_le_mul_of_nonneg_left Y P
  have C' := mul_le_mul_of_nonneg_left (Std.le_of_lt Q) V
  have H : (1-t)*(1-t)*r+t*t*r+2*(1-t)*t*r=r := by grind
  grind

def capInterior (S L : ComplexPair R) (r u : R) (p : ComplexPair R) : Prop :=
  norm (p-S)<r∧u<norm (p-L)

def capClosed (S L : ComplexPair R) (r u : R) (p : ComplexPair R) : Prop :=
  norm (p-S)≤r∧u≤norm (p-L)

def axial (S L : ComplexPair R) (k : R) : ComplexPair R :=
  S+real (k*(norm (S-L))⁻¹)*(S-L)

theorem axial_projection (S L : ComplexPair R) (k : R) (N0 : 0<norm (S-L)) :
    coordX S (S-L) (axial S L k)=k := by
  let W := S-L
  let N := norm W
  have E : N*N⁻¹=1 := Field.mul_inv_cancel (by grind)
  have Q : axial S L k-S=real (k*N⁻¹)*W := by unfold axial N W; grind
  unfold coordX
  rw [Q]
  change dot (real (k*N⁻¹)*W) W=k
  rw [dot_formula,real_mul]
  unfold N norm OrderedCircle.normSq at E ⊢
  grind

theorem axial_small_square (S L : ComplexPair R) (k : R) (N0 : 0<norm (S-L)) :
    norm (S-L)*norm (axial S L k-S)=k*k := by
  let W := S-L
  let N := norm W
  have E : N*N⁻¹=1 := Field.mul_inv_cancel (by grind)
  have Q : axial S L k-S=real (k*N⁻¹)*W := by unfold axial N W; grind
  rw [Q,norm_prod]
  have T : norm (real (k*N⁻¹):ComplexPair R)=k*k*(N⁻¹*N⁻¹) := by
    unfold norm OrderedCircle.normSq real
    dsimp
    grind
  rw [T]
  change N*(k*k*(N⁻¹*N⁻¹)*N)=k*k
  have K : N*(k*k*(N⁻¹*N⁻¹)*N)=k*k*(N*N⁻¹)*(N*N⁻¹) := by grind
  rw [K,E,Semiring.mul_one,Semiring.mul_one]

theorem axial_cross (S L p : ComplexPair R) (k : R) (N0 : 0<norm (S-L)) :
    norm (S-L)*dot (axial S L k-L) (p-L)=
      (norm (S-L)+k)*(norm (S-L)+coordX S (S-L) p) := by
  let W := S-L
  let N := norm W
  have E : N*N⁻¹=1 := Field.mul_inv_cancel (by grind)
  have Q : axial S L k-L=real (1+k*N⁻¹)*W := by
    unfold axial N W
    simp only [real_mul]
    apply ComplexPair.ext <;> simp only [re_add,im_add,re_sub,im_sub] <;> grind
  have P : p-L=(p-S)+W := by unfold W; grind
  rw [Q,P,dot_symm, dot_add_left]
  have a (v : ComplexPair R) : dot v (real (1+k*N⁻¹)*W)=(1+k*N⁻¹)*dot v W := by
    simp only [dot_formula,real_mul]
    grind
  rw [a,a]
  change N*((1+k*N⁻¹)*dot (p-S) W+(1+k*N⁻¹)*dot W W)=(N+k)*(N+dot (p-S) W)
  have H : dot W W=N := by unfold N norm OrderedCircle.normSq; rw [dot_formula]
  rw [H]
  have C : N*(1+k*N⁻¹)=N+k := by grind
  have G : N*((1+k*N⁻¹)*dot (p-S) W+(1+k*N⁻¹)*N)=
      (N*(1+k*N⁻¹))*(N+dot (p-S) W) := by grind
  rw [G,C]

theorem axial_star (S L : ComplexPair R) (r u h k : R)
    (N : 0<norm (S-L)) (H : 0≤h) (K0 : h≤k)
    (Kr : k*k<norm (S-L)*r)
    (Ku : norm (S-L)*u<(norm (S-L)+k)*(norm (S-L)+h))
    (Hl : 2*h≤u-norm (S-L)-r) :
    capInterior S L r u (axial S L k) ∧
    ∀ p : ComplexPair R,capClosed S L r u p→∀ t : R,0≤t→t<1→
      capInterior S L r u (affine t (axial S L k) p) := by
  let z := axial S L k
  have Zr : norm (z-S)<r := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left N).mp
    rw [axial_small_square S L k N]
    exact Kr
  have NKh : 0≤norm (S-L)+k := by grind
  have cross (p : ComplexPair R) (Hx : h≤coordX S (S-L) p) :
      u<dot (z-L) (p-L) := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left N).mp
    rw [axial_cross S L p k N]
    have D : norm (S-L)+h≤norm (S-L)+coordX S (S-L) p := by grind
    exact Std.lt_of_lt_of_le Ku (mul_le_mul_of_nonneg_left D NKh)
  have proj := axial_projection S L k N
  have ZU : u<norm (z-L) := by
    have F := cross z (by rw [proj]; exact K0)
    rw [dot_formula] at F
    unfold norm OrderedCircle.normSq
    grind
  refine ⟨⟨Zr,ZU⟩,?_⟩
  intro p P t T0 T1
  have B := (crescent_bounds S L p r u h P.1 P.2 (Std.le_of_lt N) H Hl).1
  exact ⟨small_segment S z p r t Zr P.1 T0 T1,outside_segment L z p u t ZU P.2 (cross p B) T0 T1⟩

end A359009.CapStar
