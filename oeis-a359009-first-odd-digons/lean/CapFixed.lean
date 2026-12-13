import CapAlgebra

namespace A359009.CapFixed
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CapAlgebra
attribute [local instance] Ring.intCast Semiring.natCast

def square (s : Int) (A : Box) : Box :=
  let V := mul s A A
  ⟨max 0 V.lo,V.hi⟩
def vn (s : Int) (A : Vec) : Box := add (square s A.1) (square s A.2)
def tests (s : Int) (A B C D : Vec) (X Y : Box) : Prop :=
  let S := va A B
  let W := vs S (va C D)
  let N := vn s W
  let r := vn s (vs B A)
  let R := vn s (vs D C)
  let H2 := sub (sub R N) r
  let nr := mul s N r
  let d := sub nr (square s ⟨X.lo,X.lo⟩)
  0≤X.lo ∧ 0≤X.hi ∧ 0≤Y.hi ∧ Y.lo= -Y.hi ∧
  2*X.lo≤H2.lo ∧ nr.hi*s≤X.hi*X.hi ∧ d.hi*s≤Y.hi*Y.hi

def capPow (s : Int) (S W : Vec) (X Y : Box) (A B : Vec) : Box :=
  let N := vn s W
  let T := vs S (va A B)
  let I := add X (vd s W T)
  let J := add Y (vd s (vq W) T)
  sub (add (square s I) (square s J)) (mul s N (vn s (vs B A)))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem square_sound {s : Int} (S : 0<s) {A : Box} {a : R} (H : Holds s A a) :
    Holds s (square s A) (a*a) := by
  have T := mul_sound s S H H
  have PS : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have Q := sq_nonneg (a:=a)
  rw [Semiring.pow_two] at Q
  have P := mul_nonneg (Std.le_of_lt PS) Q
  change ((max 0 (mul s A A).lo:Int):R)≤(s:R)*(a*a) ∧ (s:R)*(a*a)≤((mul s A A).hi:R)
  refine ⟨?_,T.2⟩
  rw [Int.max_def]
  split
  · exact T.1
  · rw [Ring.intCast_zero]; exact P

theorem vn_sound {s : Int} (S : 0<s) {A : Vec} {a : ComplexPair R} (H : Covers s A a) :
    Holds s (vn s A) (norm a) :=
  add_sound s (square_sound S H.1) (square_sound S H.2)

theorem hi_from_sq {s k u : Int} {a : R} (S : 0<s) (U : 0≤u) (K : k*s≤u*u)
    (H : (s:R)*(a*a)≤(k:R)) : (s:R)*a≤(u:R) := by
  have PS : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have PU : 0≤(u:R) := by simpa [Ring.intCast_zero] using (cast_le' (R:=R) 0 u U)
  have B := mul_le_mul_of_nonneg_right H (Std.le_of_lt PS)
  have C := cast_le' (R:=R) _ _ K
  simp only [Ring.intCast_mul] at C
  by_cases L : (s:R)*a≤(u:R)
  · exact L
  · have W : 0<((s:R)*a-(u:R))*((s:R)*a+(u:R)) := mul_pos (by grind) (by grind)
    grind

theorem cap_rectangle {s : Int} (P : 0<s)
    {a b c d p : ComplexPair R} {A B C D : Vec} (X Y : Box)
    (a' : Covers s A a) (b' : Covers s B b) (c' : Covers s C c) (d' : Covers s D d)
    (T : tests s A B C D X Y)
    (I : residual a b p≤0) (O : 0≤residual c d p) :
    Holds s X (coordX (a+b) (a+b-(c+d)) p) ∧
    Holds s Y (coordY (a+b) (a+b-(c+d)) p) := by
  let W := a+b-(c+d)
  let r := norm (b-a)
  let Rbig := norm (d-c)
  let h0 : R := (X.lo:R)*(s:R)⁻¹
  have Spos : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s P)
  have scaleH : (s:R)*h0=(X.lo:R) := by
    unfold h0
    have K : (s:R)*(s:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
    grind
  obtain ⟨hL,hU,yU,yL,T1,T2,T3⟩ := T
  have G := va_sound a' b'
  have J := va_sound c' d'
  have nw := vn_sound P (vs_sound G J)
  have rb := vn_sound P (vs_sound b' a')
  have Rb := vn_sound P (vs_sound d' c')
  have Hb := (sub_sound s (sub_sound s Rb nw) rb).1
  have V := cast_le' (R:=R) _ _ T1
  rw [Ring.intCast_mul,Ring.intCast_ofNat] at V
  have H2 : 2*h0≤Rbig-norm W-r := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left Spos).mp
    have K := Std.le_trans V Hb
    unfold W r Rbig
    grind
  have ph0 : 0≤h0 := by
    have L : 0≤(X.lo:R) := by simpa [Ring.intCast_zero] using (cast_le' (R:=R) 0 X.lo hL)
    have F : 0≤(s:R)*h0 := scaleH.symm ▸ L
    by_cases H : 0≤h0
    · exact H
    · have K := mul_neg_of_pos_of_neg Spos (show h0<0 by grind)
      grind
  have hw : 0≤norm W := by
    unfold norm OrderedCircle.normSq
    have q := sq_nonneg (a:=W.re)
    have r := sq_nonneg (a:=W.im)
    simp only [Semiring.pow_two] at q r
    grind
  rw [power_identity] at I O
  have Bnds := crescent_bounds (a+b) (c+d) p r Rbig h0 (by unfold r; grind)
    (by unfold Rbig; grind) hw ph0 H2
  have nr := mul_sound s P nw rb
  have Ash : Holds s ⟨X.lo,X.lo⟩ h0 := by unfold Holds; rw [scaleH]; exact ⟨Std.le_refl _,Std.le_refl _⟩
  have ysq := (sub_sound s nr (square_sound P Ash)).2
  have xx := (mul_le_mul_of_nonneg_left Bnds.2.1 (Std.le_of_lt Spos))
  have yy := (mul_le_mul_of_nonneg_left Bnds.2.2 (Std.le_of_lt Spos))
  have XU := hi_from_sq P hU T2 (Std.le_trans xx nr.2)
  have Yu := hi_from_sq P yU T3 (Std.le_trans yy ysq)
  have yn : (s:R)*(-coordY (a+b) W p)≤(Y.hi:R) := by
    apply hi_from_sq P yU T3
    have K : (-coordY (a+b) W p)*(-coordY (a+b) W p)=
        coordY (a+b) W p*coordY (a+b) W p := by grind
    rw [K]; exact Std.le_trans yy ysq
  have Xl := mul_le_mul_of_nonneg_left Bnds.1 (Std.le_of_lt Spos)
  rw [scaleH] at Xl
  refine ⟨⟨Xl,XU⟩,⟨?_,Yu⟩⟩
  rw [yL,Ring.intCast_neg]
  grind

theorem cap_power_sound {s : Int} (P : 0<s) {SB WB A B : Vec} {S W a b p : ComplexPair R} {X Y : Box}
    (Sb : Covers s SB S) (Wb : Covers s WB W) (a' : Covers s A a) (b' : Covers s B b)
    (x' : Holds s X (coordX S W p)) (y' : Holds s Y (coordY S W p)) :
    Holds s (capPow s SB WB X Y A B) (norm W*residual a b p) := by
  have Tb := vs_sound Sb (va_sound a' b')
  have I := add_sound s x' (vd_sound P Wb Tb)
  have J := add_sound s y' (vd_sound P (vq_sound Wb) Tb)
  have E := sub_sound s (add_sound s (square_sound P I) (square_sound P J))
    (mul_sound s P (vn_sound P Wb) (vn_sound P (vs_sound b' a')))
  rw [projected_power]
  rw [dot_symm (S-(a+b)) W,dot_symm (S-(a+b)) (quarter W)]
  exact E

end A359009.CapFixed
