import CapAnchor235

namespace A359009.CapCorners
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower CapAlgebra CapFixed CapRun CapAnchor235 CanonicalRowReplay
open FixedIntervalRecovery FixedPairReplay Vertices235
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def frame (S W : ComplexPair R) (x y : R) : ComplexPair R :=
  S+(real (x*(norm W)⁻¹)*W+real (y*(norm W)⁻¹)*quarter W)

theorem frame_coords (S W : ComplexPair R) (x y : R) (N : 0<norm W) :
    coordX S W (frame S W x y)=x ∧ coordY S W (frame S W x y)=y := by
  have V : norm W*(norm W)⁻¹=1 := Field.mul_inv_cancel (by grind)
  unfold coordX coordY frame norm OrderedCircle.normSq at *
  simp only [dot_formula,real_mul,re_add,im_add,re_sub,im_sub,quarter]
  constructor <;> grind

theorem two_corners (S L : ComplexPair R) (r u h y : R)
    (N : 0<norm (S-L)) (H : 2*h=u-norm (S-L)-r)
    (Y : y*y=norm (S-L)*r-h*h) (Y0 : 0<y) :
    let p := frame S (S-L) h y
    let q := frame S (S-L) h (-y)
    p≠q ∧ (∀ z : ComplexPair R, (norm (z-S)=r ∧ norm (z-L)=u) ↔ z=p∨z=q) := by
  let W := S-L
  let p := frame S W h y
  let q := frame S W h (-y)
  have P := frame_coords S W h y N
  have Q := frame_coords S W h (-y) N
  have Ne : p≠q := by
    intro E
    have F := congrArg (coordY S W) E
    change coordY S W p=coordY S W q at F
    have E1 : coordY S W p=y := P.2
    have E2 : coordY S W q= -y := Q.2
    grind
  have aux (z : ComplexPair R) :
      norm (z-L)=norm (z-S)+norm W+2*coordX S W z := by
    have T : z-L=(z-S)+W := by unfold W; grind
    rw [T,norm_add]
    rfl
  have fwd (z : ComplexPair R) (A : coordX S W z=h)
      (B : coordY S W z*coordY S W z=y*y) : norm (z-S)=r ∧ norm (z-L)=u := by
    have D := projection_identity (z-S) W
    change coordX S W z*coordX S W z+coordY S W z*coordY S W z=norm W*norm (z-S) at D
    rw [A,B,Y] at D
    have T : norm W*norm (z-S)=norm W*r := by change norm (S-L)*norm (z-S)=norm (S-L)*r; grind
    have E : norm (z-S)=r := by
      have Q' : norm W*(norm W)⁻¹=1 := Field.mul_inv_cancel (by grind)
      have Z := congrArg (fun t : R=>t*(norm W)⁻¹) T
      grind
    rw [aux z,A,E]
    exact ⟨rfl,by change r+norm (S-L)+2*h=u; grind⟩
  have inj (a b : ComplexPair R) (A : coordX S W a=coordX S W b)
      (B : coordY S W a=coordY S W b) : a=b := by
    have D := projection_identity (a-b) W
    have E : a-b=(a-S)-(b-S) := by grind
    have F : dot (a-b) W=0 := by rw [E,dot_sub]; change coordX S W a-coordX S W b=0; grind
    have G : dot (a-b) (quarter W)=0 := by rw [E,dot_sub]; change coordY S W a-coordY S W b=0; grind
    rw [F,G] at D
    by_cases T : a=b
    · exact T
    · have N' := norm_pos_of_ne_zero (a-b) (by intro X; exact T (by grind))
      have L := mul_pos N N'
      change 0<norm W*norm (a-b) at L
      grind
  refine ⟨Ne,fun z=>⟨?_,?_⟩⟩
  · rintro ⟨E,F⟩
    have G := aux z
    rw [E,F] at G
    change u=r+norm (S-L)+2*coordX S W z at G
    have A : coordX S W z=h := by grind
    have J := projection_identity (z-S) W
    change coordX S W z*coordX S W z+coordY S W z*coordY S W z=norm W*norm (z-S) at J
    rw [A,E] at J
    have Q' : (coordY S W z-y)*(coordY S W z+y)=0 := by unfold W at J; grind
    by_cases G' : coordY S W z=y
    · exact Or.inl (inj z p (A.trans P.1.symm) (G'.trans P.2.symm))
    · have F' : coordY S W z= -y := by grind
      exact Or.inr (inj z q (A.trans Q.1.symm) (F'.trans Q.2.symm))
  · rintro (rfl|rfl)
    · exact fwd p P.1 (by rw [P.2])
    · exact fwd q Q.1 (by rw [Q.2]; grind)

end A359009.CapCorners
