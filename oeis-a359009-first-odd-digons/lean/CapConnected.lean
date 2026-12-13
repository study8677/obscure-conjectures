import CapLocalContinuity
import CapMixed235Fast

namespace A359009.CapConnected
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open CapIntervalConnected CapLocalContinuity A359009.RadicalPower CapAlgebra CapStar
open CapRun CapAnchor235 CapBoundaryAlgebra CanonicalRowReplay FixedPairReplay Vertices235

abbrev F := Completion
abbrev Point := ComplexPair F

def OpenIn (S U : Point→Prop) : Prop :=
  ∀ p,S p→U p→∃ ε : F,0<ε∧∀ q,S q→Near ε p q→U q
def Connected (S : Point→Prop) : Prop :=
  ∀ U V : Point→Prop, OpenIn S U→OpenIn S V→
    (∀ p,S p→U p∨V p)→(∀ p,S p→U p→V p→False)→
    ∀ a b,S a→S b→U a→V b→False
def Component (S : Point→Prop) (a p : Point) : Prop :=
  ∃ T : Point→Prop, T a∧T p∧(∀ x,T x→S x)∧Connected T
def Closure (S : Point→Prop) (p : Point) : Prop :=
  ∀ ε : F,0<ε→∃ q : Point,S q∧Near ε p q

def Star (S : Point→Prop) (c : Point) : Prop :=
  S c ∧ ∀ p,S p→∀ t : F,Unit t→S (affine t c p)

theorem affine_zero (a b : Point) : affine 0 a b=a := by
  unfold affine
  have E : (1-(0:F))=1 := by grind
  rw [E]
  apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind

theorem affine_one (a b : Point) : affine 1 a b=b := by
  unfold affine
  have E : (1-(1:F))=0 := by grind
  rw [E]
  apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind

theorem segment_no_separation (S U V : Point→Prop)
    (oU : OpenIn S U) (oV : OpenIn S V)
    (cover : ∀ p,S p→U p∨V p) (disj : ∀ p,S p→U p→V p→False)
    (a b : Point) (H : ∀ t : F,Unit t→S (affine t a b))
    (I : U a) (J : V b) : False := by
  let A := fun t : F=>U (affine t a b)
  let B := fun t : F=>V (affine t a b)
  have Aopen : Open01 A := by
    intro t T T'
    obtain ⟨ε,e,K⟩ := oU _ (H t T) T'
    obtain ⟨d,D,M⟩ := near_affine a b t ε e
    exact ⟨d,D,fun v V' W=>K _ (H v V') (M v W)⟩
  have Bopen : Open01 B := by
    intro t T T'
    obtain ⟨ε,e,K⟩ := oV _ (H t T) T'
    obtain ⟨d,D,M⟩ := near_affine a b t ε e
    exact ⟨d,D,fun v V' W=>K _ (H v V') (M v W)⟩
  have C : A 0 := by unfold A; rwa [affine_zero]
  have D : B 1 := by unfold B; rwa [affine_one]
  exact interval01_connected A B Aopen Bopen
    (fun t T=>cover _ (H t T)) (fun t T=>disj _ (H t T)) C D

theorem star_connected (S : Point→Prop) (a : Point) (H : Star S a) : Connected S := by
  intro U V oU oV cover disj x y X Y Ux Vy
  rcases cover a H.1 with Ua|Va
  · exact segment_no_separation _ _ _ oU oV cover disj a y (H.2 y Y) Ua Vy
  · have aux (p : Point) (P : S p) : V p∨U p := (cover p P).symm
    exact segment_no_separation _ _ _ oV oU aux (fun p P A B=>disj p P B A) a x (H.2 x X) Va Ux

theorem negative_open (S : Point→Prop) (a b : Point) :
    OpenIn S (fun p=>residual a b p<0) := by
  intro p _ P
  have E : 0< -residual a b p := by grind
  obtain ⟨d,D,H⟩ := local_residual a b p _ E
  refine ⟨d,D,fun q _ Q=>?_⟩
  have G := (H q Q).2
  grind

theorem positive_open (S : Point→Prop) (a b : Point) :
    OpenIn S (fun p=>0<residual a b p) := by
  intro p _ P
  obtain ⟨d,D,H⟩ := local_residual a b p _ P
  refine ⟨d,D,fun q _ Q=>?_⟩
  have G := (H q Q).1
  grind

theorem negative_rigid (S : Point→Prop) (T : Connected S) (a b x y : Point)
    (NZ : ∀ p,S p→residual a b p≠0) (X : S x) (Y : S y)
    (P : residual a b x<0) : residual a b y<0 := by
  by_cases K : residual a b y<0
  · exact K
  · have Z := NZ y Y
    have U : 0<residual a b y := by grind
    have cover (p : Point) (P : S p) : residual a b p<0∨0<residual a b p := by
      have W := NZ p P
      grind
    exact False.elim (T _ _ (negative_open S a b) (positive_open S a b) cover
      (fun _ _ K L=>by grind) _ _ X Y P U)

theorem positive_rigid (S : Point→Prop) (T : Connected S) (a b x y : Point)
    (NZ : ∀ p,S p→residual a b p≠0) (X : S x) (Y : S y)
    (P : 0<residual a b x) : 0<residual a b y := by
  by_cases K : 0<residual a b y
  · exact K
  · have Z := NZ y Y
    have U : residual a b y<0 := by grind
    have H := negative_rigid S T a b y x NZ Y X U
    grind

def OpenCap (P : Nat→Point) := capInterior (center P) (large P) (smallRadiusSq P) (largeRadiusSq P)
def ClosedCap (P : Nat→Point) := capClosed (center P) (large P) (smallRadiusSq P) (largeRadiusSq P)
def Away (P : Nat→Point) (p : Point) : Prop := ∀ i j : Nat,i<j→j<235→residual (P i) (P j) p≠0

theorem open_cap_sign (P : Nat→Point) (p : Point) :
    OpenCap P p ↔ residual (P 0) (P 2) p<0∧0<residual (P 18) (P 140) p := by
  rw [power_identity,power_identity]
  unfold OpenCap capInterior center large smallRadiusSq largeRadiusSq
  grind

theorem closed_cap_sign (P : Nat→Point) (p : Point) :
    ClosedCap P p ↔ residual (P 0) (P 2) p≤0∧0≤residual (P 18) (P 140) p := by
  rw [power_identity,power_identity]
  unfold ClosedCap capClosed center large smallRadiusSq largeRadiusSq
  grind

theorem open_cap_star {P : Nat→Point} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    Star (OpenCap P) (anchor P) := by
  obtain ⟨A,T⟩ := cap_star_certified M
  refine ⟨A,?_⟩
  intro p H t ⟨t0,t1⟩
  by_cases I : t=1
  · rw [I,affine_one]
    exact H
  · have K : ClosedCap P p := by
      have D := (open_cap_sign P p).mp H
      exact (closed_cap_sign P p).mpr ⟨Std.le_of_lt D.1,Std.le_of_lt D.2⟩
    exact T p K t t0 (by grind)

theorem cap_away {P : Nat→Point} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : Point) (H : OpenCap P p) : Away P p := by
  obtain ⟨L,U⟩ := (open_cap_sign P p).mp H
  intro i j IJ J
  by_cases A : (i,j)=(0,2)
  · cases A
    exact by grind
  by_cases B : (i,j)=(18,140)
  · cases B
    exact by grind
  exact CapMixed235Fast.certificate M p (Std.le_of_lt L) (Std.le_of_lt U) i j IJ J A B

theorem actual_component {P : Nat→Point} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) (p : Point) :
    Component (Away P) (anchor P) p ↔ OpenCap P p := by
  have star := open_cap_star M
  constructor
  · rintro ⟨C,A,B,S,T⟩
    have L := (open_cap_sign P _).mp star.1
    exact (open_cap_sign P p).mpr
      ⟨negative_rigid C T (P 0) (P 2) _ _ (fun x X=>S x X 0 2 (by decide) (by decide)) A B L.1,
       positive_rigid C T (P 18) (P 140) _ _ (fun x X=>S x X 18 140 (by decide) (by decide)) A B L.2⟩
  · intro H
    exact ⟨OpenCap P,star.1,H,cap_away M,star_connected _ _ star⟩

theorem actual_closure {P : Nat→Point} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) (p : Point) :
    Closure (OpenCap P) p ↔ ClosedCap P p := by
  constructor
  · intro H
    apply (closed_cap_sign P p).mpr
    constructor
    · by_cases X : residual (P 0) (P 2) p≤0
      · exact X
      · obtain ⟨ε,E,Q⟩ := positive_open (fun _=>True) (P 0) (P 2) p trivial (by grind)
        obtain ⟨q,A,B⟩ := H ε E
        have D := (open_cap_sign P q).mp A
        have W := Q q trivial B
        grind
    · by_cases X : 0≤residual (P 18) (P 140) p
      · exact X
      · obtain ⟨ε,E,Q⟩ := negative_open (fun _=>True) (P 18) (P 140) p trivial (by grind)
        obtain ⟨q,A,B⟩ := H ε E
        have D := (open_cap_sign P q).mp A
        have W := Q q trivial B
        grind
  · intro H ε E
    obtain ⟨d,D,Q⟩ := near_affine (anchor P) p 1 ε E
    obtain ⟨e,e0,e1,eD⟩ := small_parameter d (1:F) D (by grind)
    let t : F := 1-e
    have J : Close d (t-1) := by unfold Close t; grind
    have W := Q t J
    rw [affine_one] at W
    exact ⟨affine t (anchor P) p,(cap_star_certified M).2 p H t (by unfold t; grind)
      (by unfold t; grind),W⟩

end A359009.CapConnected
