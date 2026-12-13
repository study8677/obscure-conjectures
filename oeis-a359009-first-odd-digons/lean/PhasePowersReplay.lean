import CheckedPhaseHalfTurn

namespace A359009.PhasePowersReplay
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry OrderedRing OrderedCircle
open FixedIntervalRecovery FixedPairReplay
attribute [local instance] Ring.intCast Semiring.natCast

def vm (s : Int) (A B : Vec) : Vec :=
  (sub (mul s A.1 B.1) (mul s A.2 B.2),add (mul s A.1 B.2) (mul s A.2 B.1))

def vpow (s : Int) (A : Vec) : Nat→Vec
  | 0 => (exactI s 1,exactI s 0)
  | j+1 => vm s (vpow s A j) A

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem vm_sound {s : Int} (S : 0<s) {A B : Vec} {a b : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) : Covers s (vm s A B) (a*b) := by
  unfold Covers
  rw [re_mul,im_mul]
  exact ⟨sub_sound s (mul_sound s S X.1 Y.1) (mul_sound s S X.2 Y.2),
    add_sound s (mul_sound s S X.1 Y.2) (mul_sound s S X.2 Y.1)⟩

theorem powers_sound {s : Int} (S : 0<s) {A : Vec} {a : ComplexPair R}
    (X : Covers s A a) (j : Nat) : Covers s (vpow s A j) (a^j) := by
  induction j with
  | zero =>
    rw [vpow,Semiring.pow_zero]
    have U := exact_sound (R:=R) s 1
    have V := exact_sound (R:=R) s 0
    rw [Ring.intCast_one] at U
    rw [Ring.intCast_zero] at V
    exact ⟨U,V⟩
  | succ j ih =>
    rw [vpow,Semiring.pow_succ]
    exact vm_sound S ih X

theorem root_of_square_enclosure {s : Int} (S : 0<s) {A : Box} {x : R}
    (H : Holds s A (x*x)) (X : 0≤x) (l u : Int)
    (L : 0≤l) (U : 0≤u) (L' : l*l≤s*A.lo) (U' : s*A.hi≤u*u) :
    Holds s ⟨l,u⟩ x := by
  have pos : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have o : 0≤(s:R)*x := mul_nonneg (Std.le_of_lt pos) X
  have a := mul_le_mul_of_nonneg_left H.1 (Std.le_of_lt pos)
  have b := mul_le_mul_of_nonneg_left H.2 (Std.le_of_lt pos)
  have l0 : 0≤(l:R) := by simpa [Ring.intCast_zero] using (cast_le' (R:=R) 0 l L)
  have u0 : 0≤(u:R) := by simpa [Ring.intCast_zero] using (cast_le' (R:=R) 0 u U)
  have c := cast_le' (R:=R) _ _ L'
  have d := cast_le' (R:=R) _ _ U'
  simp only [Ring.intCast_mul] at c d
  change (l:R)≤(s:R)*x ∧ (s:R)*x≤(u:R)
  constructor
  · by_cases F : (l:R)≤(s:R)*x
    · exact F
    · have G : 0<((l:R)-(s:R)*x)*((l:R)+(s:R)*x) := mul_pos (by grind) (by grind)
      grind
  · by_cases F : (s:R)*x≤(u:R)
    · exact F
    · have G : 0<((s:R)*x-(u:R))*((s:R)*x+(u:R)) := mul_pos (by grind) (by grind)
      grind

theorem unit_imaginary_enclosure {s : Int} (S : 0<s) {A : Box} {a : ComplexPair R}
    (Y : Holds s A a.re) (H : norm a=1) (X : 0≤a.im) (l u : Int)
    (L : 0≤l) (U : 0≤u)
    (L' : l*l≤s*(sub (exactI s 1) (mul s A A)).lo)
    (U' : s*(sub (exactI s 1) (mul s A A)).hi≤u*u) : Holds s ⟨l,u⟩ a.im := by
  have B := exact_sound (R:=R) s 1
  rw [Ring.intCast_one] at B
  have C := sub_sound s B (mul_sound s S Y Y)
  have D : a.im*a.im=1-a.re*a.re := by
    unfold norm OrderedCircle.normSq at H
    grind
  rw [←D] at C
  exact root_of_square_enclosure S C X l u L U L' U'


def down (q : Int) (A : Box) : Box := ⟨A.lo/q,-((-A.hi)/q)⟩

theorem down_sound {s q : Int} (Q : 0<q) {A : Box} {a : R}
    (H : Holds (s*q) A a) : Holds s (down q A) a := by
  have T : 0<(q:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 q Q)
  have L := cast_le' (R:=R) _ _ (floor_le_right_product A.lo q Q)
  have U := cast_le' (R:=R) _ _ (ceil_right_product A.hi q Q)
  rw [Ring.intCast_mul] at L U
  obtain ⟨X,Y⟩ := H
  rw [Ring.intCast_mul] at X Y
  change ((A.lo/q:Int):R)≤(s:R)*a ∧ (s:R)*a≤((-((-A.hi)/q):Int):R)
  constructor
  · exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right T).mp (by
      have E := Std.le_trans L X
      grind)
  · exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right T).mp (by
      have E := Std.le_trans Y U
      grind)

def asPoint (p : R×R) : ComplexPair R := ⟨p.1,p.2⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_powers (P : Int→R×R) (Z : P 0=(1,0))
    (A : ∀ a b,P (a+b)=cmul (P a) (P b)) (k : Nat) :
    asPoint (P (k:Int))=(asPoint (P 1))^k := by
  induction k with
  | zero =>
    change asPoint (P 0)=(asPoint (P 1))^0
    rw [Z,Semiring.pow_zero]
    rfl
  | succ k ih =>
    rw [Int.natCast_succ,A,Semiring.pow_succ,←ih]
    rfl

end A359009.PhasePowersReplay
