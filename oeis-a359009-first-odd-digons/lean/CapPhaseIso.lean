import CapLabelPermutation

namespace A359009.CapPhaseIso
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open PhaseDihedral CapTopoIso CapArrangementIso CapLabelPermutation CapConnected
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235 PhasePowersReplay

abbrev Pt := ComplexPair Completion

theorem conj_diff (a b : Pt) : conj (a-b)=conj a-conj b := by
  apply ComplexPair.ext <;> simp only [re_conj,im_conj,re_sub,im_sub] <;> grind
theorem conj_twice (p : Pt) : conj (conj p)=p := by
  apply ComplexPair.ext <;> simp only [re_conj,im_conj] <;> grind

theorem rotation_metric (u : Pt) (U : norm u=1) (x y : Pt) :
    norm (u*y-u*x)=norm (y-x) := by
  have J : u*y-u*x=u*(y-x) := by grind
  rw [J,norm_prod,U,Semiring.one_mul]

theorem rotation_surj (u : Pt) (U : norm u=1) (y : Pt) : ∃ x,u*x=y := by
  have K : u*conj u=1 := by rw [mul_conj,U]; rfl
  exact ⟨conj u*y,by rw [←Semiring.mul_assoc,K,Semiring.one_mul]⟩

theorem rotation_inj (u : Pt) (U : norm u=1) (x y : Pt) (E : u*x=u*y) : x=y := by
  have K : conj u*u=1 := by rw [CommSemiring.mul_comm,mul_conj,U]; rfl
  have W := congrArg (fun p : Pt=>conj u*p) E
  simpa only [←Semiring.mul_assoc,K,Semiring.one_mul] using W

theorem reflect_metric (u : Pt) (U : norm u=1) (x y : Pt) :
    norm (u*conj y-u*conj x)=norm (y-x) := by
  rw [rotation_metric u U,←conj_diff,norm_conj]

theorem reflect_surj (u : Pt) (U : norm u=1) (y : Pt) : ∃ x,u*conj x=y := by
  obtain ⟨p,E⟩ := rotation_surj u U y
  exact ⟨conj p,by rwa [conj_twice]⟩

theorem reflect_inj (u : Pt) (U : norm u=1) (x y : Pt) (E : u*conj x=u*conj y) : x=y := by
  have A := rotation_inj u U _ _ E
  have B := congrArg conj A
  simpa only [conj_twice] using B

def PointList (P : Int→Completion×Completion) (j : Nat) : Pt := pt P (j:Int)

theorem rotation_arrangement (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (t : Int) :
    ArrangementIso (PointList P) (fun p=>pt P t*p) (permute (rotate t)) := by
  have V := unit P U t
  have G := rotate_perm t
  refine ⟨isometric_topo _ (rotation_surj _ V) (rotation_inj _ V) (rotation_metric _ V),
    rotation_metric _ V,perm_valid G,perm_surj G,perm_inj G,?_⟩
  intro k _ p
  unfold permute
  rw [sorted_power]
  unfold PointList rotate CapArrangement.pw
  rw [idx_cast,idx_cast]
  exact translated_powers P A U 235 H t k.1 k.2 p

theorem reflection_arrangement (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (t : Int) :
    ArrangementIso (PointList P) (fun p=>pt P t*conj p) (permute (reflect t)) := by
  have V := unit P U t
  have G := reflect_perm t
  refine ⟨isometric_topo _ (reflect_surj _ V) (reflect_inj _ V) (reflect_metric _ V),
    reflect_metric _ V,perm_valid G,perm_surj G,perm_inj G,?_⟩
  intro k _ p
  unfold permute
  rw [sorted_power]
  unfold PointList reflect CapArrangement.pw
  rw [idx_cast,idx_cast]
  exact reflected_powers P O A U 235 H t k.1 k.2 p

theorem literal_orbits235 :
    ∃ P : Int→Completion×Completion,
      let V := PointList P
      LiteralFace V (OpenCap V) ∧
      ∀ t : Int,
        LiteralFace V (Image (fun p=>pt P t*p) (OpenCap V)) ∧
        LiteralFace V (Image (fun p=>pt P t*conj p) (OpenCap V)) := by
  obtain ⟨P,O,Z,A,U,H⟩ := CirclePolynomials.ordered_phase_exists 235 (by decide)
  have N : (P 235).2=0 := by
    change (P (↑(235:Nat):Int)).2=0
    rw [Z]
  have Z' : P 235=(-1,0) := Z
  let V := PointList P
  have M : ∀ i<235,Covers s (boxAt boxes i) (V i) := supports P O A (U 1) N H
  have E : LiteralFace V (OpenCap V) := literal_cap M
  exact ⟨P,E,fun t=>⟨image_literal (rotation_arrangement P A U Z' t) _ E,
    image_literal (reflection_arrangement P O A U Z' t) _ E⟩⟩

end A359009.CapPhaseIso
