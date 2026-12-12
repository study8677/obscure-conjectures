import NormalizeTriangle

namespace EquilateralChord.LiteralGeometry
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open EvenChordGeometry NormalizeTriangle EquilateralIntersections IndexedCount

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure FinePhase (R : Type) [Field R] [LE R] [LT R] (k : Nat) where
  P : Int→R×R
  posK : 0<k
  zero : P 0=(1,0)
  half : P (12*(k:Int))=(-1,0)
  add : ∀ i j, P (i+j)=OrderedCircle.cmul (P i) (P j)
  unit : ∀ i, OrderedCircle.normSq (P i).1 (P i).2=1
  pos : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2

namespace FinePhase

variable {k : Nat} (F : FinePhase R k)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def Z (i : Int) := circleZ F.P i

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Z_unit (i : Int) : norm (F.Z i)=1 := F.unit _
omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Z_add (i j : Int) : F.Z (i+j)=F.Z i*F.Z j := circleZ_add F.P F.add _ _

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Z_half (i : Int) : F.Z (i+6*k)= -F.Z i := by
  apply half_turn_circleZ F.P (6*(k:Int)) i _ F.add
  rw [show 6*(k:Int)+6*k=12*k by omega]; exact F.half

theorem Z_eq_div (i j : Int) : F.Z i=F.Z j ↔ (12*(k:Int))∣i-j := by
  have hk := F.posK
  have H : F.P (6*(k:Int)+6*k)=(-1,0) := by rw [show 6*(k:Int)+6*k=12*k by omega]; exact F.half
  have T := circleZ_eq_iff_div F.P (6*(k:Int)) i j (by omega) F.zero H F.add F.unit
    (by intro j h1 h2; exact F.pos j h1 (by omega))
  rw [show 2*(6*(k:Int))=12*k by omega] at T
  exact T

theorem Z_eq_up_to_sign (i j : Int) : (F.Z i=F.Z j ∨ F.Z i= -F.Z j) ↔ i%(6*(k:Int))=j%(6*(k:Int)) := by
  have K := F.posK
  constructor
  · rintro (E|E)
    · have D := (F.Z_eq_div i j).mp E
      obtain ⟨m,D⟩ := D
      have H : i=j+(6*(k:Int))*(2*m) := by grind
      rw [H,Int.add_mul_emod_self_left]
    · rw [← F.Z_half j] at E
      have D := (F.Z_eq_div i (j+6*k)).mp E
      obtain ⟨m,D⟩ := D
      have H : i=j+(6*(k:Int))*(2*m+1) := by grind
      rw [H,Int.add_mul_emod_self_left]
  · intro H
    have I := Int.emod_add_mul_ediv i (6*(k:Int))
    have J := Int.emod_add_mul_ediv j (6*(k:Int))
    rw [H] at I
    let m := i/(6*(k:Int))-j/(6*(k:Int))
    have D : i-j=(6*(k:Int))*m := by dsimp [m]; grind
    have Z := Int.emod_add_mul_ediv m 2
    by_cases e : m%2=0
    · left
      apply (F.Z_eq_div i j).mpr
      exact ⟨m/2,by rw [D,show m=2*(m/2) by omega]; grind⟩
    · right
      rw [←F.Z_half j]
      apply (F.Z_eq_div i (j+6*k)).mpr
      refine ⟨m/2,?_⟩
      have H1 : m=2*(m/2)+1 := by omega
      have H2 : i-(j+6*k)=i-j-6*k := by omega
      rw [H2,D,H1]
      grind

def OnChord (s e : Int) (p : ComplexPair R) : Prop :=
  onSegment (F.Z (s-e)) (F.Z (s+e)) p

def RawEdge (a b : ComplexPair R) : Prop :=
  ∃ i j : Int, 0≤i ∧ i<j ∧ j<6*(k:Int) ∧
    onSegment (F.Z (2*i)) (F.Z (2*j)) a ∧ onSegment (F.Z (2*i)) (F.Z (2*j)) b

def Literal (a b c : ComplexPair R) : Prop :=
  a≠b ∧ b≠c ∧ c≠a ∧ norm (b-a)=norm (c-a) ∧ norm (b-a)=norm (c-b) ∧
    F.RawEdge a b ∧ F.RawEdge b c ∧ F.RawEdge c a

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chord_projection (s e : Int) (a : ComplexPair R) (ha : F.OnChord s e a) :
    dot a (F.Z s)=(F.Z e).re := by
  obtain ⟨L,H⟩ := chord_dot_values F.P F.zero F.add F.unit s e
  exact segment_preserves_line _ _ _ _ _ L H ha

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chord_edge (s e : Int) (a b : ComplexPair R) (ha : F.OnChord s e a) (hb : F.OnChord s e b) :
    dot (b-a) (F.Z s)=0 := by
  rw [dot_sub,F.chord_projection _ _ _ ha,F.chord_projection _ _ _ hb]
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem edge_labels (a b : ComplexPair R) (h : F.RawEdge a b) :
    ∃ t e : Int, 0<e ∧ e<6*(k:Int) ∧ t%2=e%2 ∧ F.OnChord t e a ∧ F.OnChord t e b := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  refine ⟨i+j,j-i,by omega,by omega,by omega,?_,?_⟩
  · unfold OnChord
    rw [show i+j-(j-i)=2*i by omega,show i+j+(j-i)=2*j by omega]
    exact h4
  · unfold OnChord
    rw [show i+j-(j-i)=2*i by omega,show i+j+(j-i)=2*j by omega]
    exact h5

theorem chord_shift (s e m : Int) (a : ComplexPair R) :
    F.OnChord (s+12*(k:Int)*m) e a ↔ F.OnChord s e a := by
  have L (i : Int) : F.Z (i+12*(k:Int)*m)=F.Z i :=
    (F.Z_eq_div _ _).mpr ⟨m,by omega⟩
  unfold OnChord
  rw [show s+12*(k:Int)*m-e=(s-e)+12*k*m by grind,
    show s+12*(k:Int)*m+e=(s+e)+12*k*m by grind,L,L]

theorem chord_flip (s e : Int) (a : ComplexPair R) :
    F.OnChord (s+6*(k:Int)) (6*(k:Int)-e) a ↔ F.OnChord s e a := by
  have H : F.P (6*(k:Int)+6*k)=(-1,0) := by rw [show 6*(k:Int)+6*k=12*k by omega]; exact F.half
  obtain ⟨A,B,_,_⟩ := flip_chord F.P (6*(k:Int)) s e H F.add
  unfold OnChord Z
  rw [A,B]
  exact ⟨onSegment_swap _ _ _,onSegment_swap _ _ _⟩

theorem reorient_chord (s t e : Int) (a b : ComplexPair R)
    (E : s%(6*(k:Int))=t%(6*(k:Int)))
    (he : 0<e ∧ e<6*(k:Int)) (par : t%2=e%2)
    (ha : F.OnChord t e a) (hb : F.OnChord t e b) :
    ∃ f, 0<f ∧ f<6*(k:Int) ∧ s%2=f%2 ∧ F.OnChord s f a ∧ F.OnChord s f b := by
  rcases (F.Z_eq_up_to_sign t s).mpr E.symm with Z|Z
  · obtain ⟨m,M⟩ := (F.Z_eq_div _ _).mp Z
    have T : t=s+12*(k:Int)*m := by omega
    rw [T,F.chord_shift] at ha hb
    rw [T] at par
    have P : (12*(k:Int)*m)%2=0 := by
      rw [show 12*(k:Int)*m=2*(6*(k:Int)*m) by grind]; omega
    exact ⟨e,he.1,he.2,by omega,ha,hb⟩
  · rw [←F.Z_half s] at Z
    obtain ⟨m,M⟩ := (F.Z_eq_div _ _).mp Z
    have T : t=s+6*(k:Int)+12*(k:Int)*m := by omega
    rw [T,F.chord_shift] at ha hb
    rw [←show 6*(k:Int)-(6*k-e)=e by omega] at ha hb
    rw [F.chord_flip] at ha hb
    rw [T] at par
    have P : (12*(k:Int)*m)%2=0 := by
      rw [show 12*(k:Int)*m=2*(6*(k:Int)*m) by grind]; omega
    exact ⟨6*(k:Int)-e,by omega,by omega,by omega,ha,hb⟩

end FinePhase

end EquilateralChord.LiteralGeometry
