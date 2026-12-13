import IntegerCensusBridge

namespace A359009.FixedIntervalRecovery
open Lean.Grind Std OrderedRing Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

structure Box where
  lo : Int
  hi : Int
deriving Repr, DecidableEq

def add (A B : Box) : Box := ⟨A.lo+B.lo,A.hi+B.hi⟩
def sub (A B : Box) : Box := ⟨A.lo-B.hi,A.hi-B.lo⟩
def mul (s : Int) (A B : Box) : Box :=
  let p := A.lo*B.lo
  let q := A.lo*B.hi
  let r := A.hi*B.lo
  let t := A.hi*B.hi
  ⟨min (min p q) (min r t)/s,-((-max (max p q) (max r t))/s)⟩

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Holds (s : Int) (A : Box) (x : R) : Prop := (A.lo:R)≤(s:R)*x ∧ (s:R)*x≤(A.hi:R)

theorem add_sound (s : Int) {A B : Box} {x y : R} (X : Holds s A x) (Y : Holds s B y) :
    Holds s (add A B) (x+y) := by
  change (Int.cast (R:=R) (A.lo+B.lo))≤(s:R)*(x+y) ∧
    (s:R)*(x+y)≤Int.cast (R:=R) (A.hi+B.hi)
  obtain ⟨L,U⟩ := X
  obtain ⟨M,V⟩ := Y
  constructor <;> grind

theorem sub_sound (s : Int) {A B : Box} {x y : R} (X : Holds s A x) (Y : Holds s B y) :
    Holds s (sub A B) (x-y) := by
  change (Int.cast (R:=R) (A.lo-B.hi))≤(s:R)*(x-y) ∧
    (s:R)*(x-y)≤Int.cast (R:=R) (A.hi-B.lo)
  obtain ⟨L,U⟩ := X
  obtain ⟨M,V⟩ := Y
  constructor <;> grind

theorem product_corner_bound (a b c d x y l u : R)
    (ax : a≤x) (xb : x≤b) (cy : c≤y) (yd : y≤d)
    (ac : l≤a*c) (ad : l≤a*d) (bc : l≤b*c) (bd : l≤b*d)
    (acu : a*c≤u) (adu : a*d≤u) (bcu : b*c≤u) (bdu : b*d≤u) :
    l≤x*y ∧ x*y≤u := by
  have aux (k : R) (lc : l≤k*c) (ld : l≤k*d) (cu : k*c≤u) (du : k*d≤u) :
      l≤k*y ∧ k*y≤u := by
    by_cases h : 0≤k
    · exact ⟨Std.le_trans lc (mul_le_mul_of_nonneg_left cy h),
        Std.le_trans (mul_le_mul_of_nonneg_left yd h) du⟩
    · have hn : k≤0 := by grind
      exact ⟨Std.le_trans ld (mul_le_mul_of_nonpos_left yd hn),
        Std.le_trans (mul_le_mul_of_nonpos_left cy hn) cu⟩
  obtain ⟨al,au⟩ := aux a ac ad acu adu
  obtain ⟨bl,bu⟩ := aux b bc bd bcu bdu
  by_cases h : 0≤y
  · exact ⟨Std.le_trans al (mul_le_mul_of_nonneg_right ax h),
      Std.le_trans (mul_le_mul_of_nonneg_right xb h) bu⟩
  · have hn : y≤0 := by grind
    exact ⟨Std.le_trans bl (mul_le_mul_of_nonpos_right xb hn),
      Std.le_trans (mul_le_mul_of_nonpos_right ax hn) au⟩

theorem floor_le_right_product (x s : Int) (S : 0<s) : x/s*s≤x :=
  Int.ediv_mul_le x (by omega)

theorem ceil_right_product (x s : Int) (S : 0<s) : x≤-((-x)/s)*s := by
  have E := floor_le_right_product (-x) s S
  rw [Int.neg_mul]
  omega

theorem cast_lt' (a b : Int) (H : a<b) : (a:R)<(b:R) := by
  by_cases K : (a:R)<(b:R)
  · exact K
  · have E : (b:R)≤(a:R) := by grind
    have C := le_of_intCast_le_intCast b a E
    omega

theorem cast_le' (a b : Int) (H : a≤b) : (a:R)≤(b:R) := by
  by_cases K : (a:R)≤(b:R)
  · exact K
  · have E : (b:R)<(a:R) := by grind
    have C := lt_of_intCast_lt_intCast b a E
    omega

theorem mul_sound (s : Int) (S : 0<s) {A B : Box} {x y : R}
    (X : Holds s A x) (Y : Holds s B y) : Holds s (mul s A B) (x*y) := by
  let p := A.lo*B.lo
  let q := A.lo*B.hi
  let r := A.hi*B.lo
  let t := A.hi*B.hi
  let l := min (min p q) (min r t)
  let u := max (max p q) (max r t)
  have LP : l≤p := Std.le_trans (min_le_left) (min_le_left)
  have LQ : l≤q := Std.le_trans (min_le_left) (min_le_right)
  have LR : l≤r := Std.le_trans (min_le_right) (min_le_left)
  have LT : l≤t := Std.le_trans (min_le_right) (min_le_right)
  have PU : p≤u := Std.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
  have QU : q≤u := Std.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _)
  have RU : r≤u := Std.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
  have TU : t≤u := Std.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
  have Su : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have C := product_corner_bound (A.lo:R) (A.hi:R) (B.lo:R) (B.hi:R)
      ((s:R)*x) ((s:R)*y) (l:R) (u:R) X.1 X.2 Y.1 Y.2
      (by simpa only [p,Ring.intCast_mul] using (cast_le' (R:=R) l p LP))
      (by simpa only [q,Ring.intCast_mul] using (cast_le' (R:=R) l q LQ))
      (by simpa only [r,Ring.intCast_mul] using (cast_le' (R:=R) l r LR))
      (by simpa only [t,Ring.intCast_mul] using (cast_le' (R:=R) l t LT))
      (by simpa only [p,Ring.intCast_mul] using (cast_le' (R:=R) p u PU))
      (by simpa only [q,Ring.intCast_mul] using (cast_le' (R:=R) q u QU))
      (by simpa only [r,Ring.intCast_mul] using (cast_le' (R:=R) r u RU))
      (by simpa only [t,Ring.intCast_mul] using (cast_le' (R:=R) t u TU))
  have L := floor_le_right_product l s S
  have U := ceil_right_product u s S
  change ((l/s:Int):R)≤(s:R)*(x*y) ∧ (s:R)*(x*y)≤((-((-u)/s):Int):R)
  have CL := cast_le' (R:=R) _ _ L
  have CU := cast_le' (R:=R) _ _ U
  rw [Ring.intCast_mul] at CL CU
  constructor
  · apply (mul_le_mul_iff_of_pos_right Su).mp
    have E := Std.le_trans CL C.1
    grind
  · apply (mul_le_mul_iff_of_pos_right Su).mp
    have E := Std.le_trans C.2 CU
    grind

theorem upper_negative (s : Int) (S : 0<s) (A : Box) (x : R)
    (X : Holds s A x) (H : A.hi<0) : x<0 := by
  have B : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have U := X.2
  have H' : (A.hi:R)<0 := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) A.hi 0 H)
  have C : (s:R)*x<0 := Std.lt_of_le_of_lt U H'
  by_cases L : 0≤x
  · have K := mul_nonneg (Std.le_of_lt B) L
    grind
  · grind

end A359009.FixedIntervalRecovery
