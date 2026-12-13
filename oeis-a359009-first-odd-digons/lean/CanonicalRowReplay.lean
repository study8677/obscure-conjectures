import CoordinateTape

namespace A359009.CanonicalRowReplay
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay
open A359009.IntegerCensusBridge A359009.DigonCutCertificate A359009.RadicalPower
attribute [local instance] Ring.intCast Semiring.natCast

def zvec : Vec := (⟨0,0⟩,⟨0,0⟩)
def boxAt (T : Array Vec) (i : Nat) : Vec := T[i]?.getD zvec

def labelOK (n a b c e f : Nat) : Prop :=
  e<f ∧ f<n ∧ (e,f)≠(0,a) ∧ (e,f)≠(b,c)
instance : Decidable (labelOK n a b c e f) := inferInstanceAs (Decidable (_∧_∧_∧_))

def check (s : Int) (n : Nat) (T : Array Vec) (a b c k : Nat) : Bool :=
  let O := boxAt T 0
  let A := boxAt T a
  let B := boxAt T b
  let C := boxAt T c
  let D := nbox O A B C
  decide (0<(vd s D D).lo) &&
  if k=0 then decide ((dbox s O A B C).hi≤0)
  else
    let e := k/n-1
    let f := k%n
    decide (labelOK n a b c e f) &&
    decide ((sbox s O A B C (boxAt T e) (boxAt T f)).hi<0)

def checkRow (s : Int) (n : Nat) (T : Array Vec) (a b : Nat) (V : Array Nat) : Bool :=
  decide (V.size=n-b-1) &&
  (List.range V.size).all (fun j=>check s n T a b (b+1+j) (V[j]?.getD 1))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem upper_nonpos {s : Int} (S : 0<s) {A : Box} {x : R}
    (X : Holds s A x) (H : A.hi≤0) : x≤0 := by
  have B : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have H' : (A.hi:R)≤0 := by simpa [Ring.intCast_zero] using (cast_le' (R:=R) A.hi 0 H)
  have C : (s:R)*x≤0 := Std.le_trans X.2 H'
  by_cases L : 0<x
  · have K := mul_pos B L
    grind
  · grind

theorem lower_pos {s : Int} (S : 0<s) {A : Box} {x : R}
    (X : Holds s A x) (H : 0<A.lo) : 0<x := by
  have B : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have H' : 0<(A.lo:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 A.lo H)
  have C : 0<(s:R)*x := Std.lt_of_lt_of_le H' X.1
  by_cases L : x≤0
  · have K := mul_le_mul_of_nonneg_left L (Std.le_of_lt B)
    rw [Semiring.mul_zero] at K
    grind
  · grind

def CutOrSingle (n : Nat) (P : Nat→ComplexPair R) (a b c : Nat) : Prop :=
  ∀ x y : ComplexPair R, x≠y→
    residual (P 0) (P a) x=0→residual (P b) (P c) x=0→
    residual (P 0) (P a) y=0→residual (P b) (P c) y=0→
    ∃ e f : Nat,labelOK n a b c e f ∧ residual (P e) (P f) x*residual (P e) (P f) y<0

theorem sound {s : Int} (S : 0<s) (n : Nat) (T : Array Vec) (P : Nat→ComplexPair R)
    (V : ∀ i<n,Covers s (boxAt T i) (P i))
    (a b c k : Nat) (ha : a<n) (hb : b<n) (hc : c<n)
    (K : check s n T a b c k=true) : CutOrSingle n P a b c := by
  have O := V 0 (by omega)
  have A := V a ha
  have B := V b hb
  have C := V c hc
  unfold check at K
  dsimp only at K
  rw [Bool.and_eq_true] at K
  obtain ⟨J,K⟩ := K
  have NN := lower_pos S (norm_sound S (normal_sound O A B C)) (of_decide_eq_true J)
  intro x y NE h1 h2 h3 h4
  by_cases F : k=0
  · rw [ite_eq_left F] at K
    have D := upper_nonpos S (disc_sound S O A B C) (of_decide_eq_true K)
    exact False.elim (NE (excludes_two_crossings _ _ _ _ _ _ NN h1 h2 h3 h4 D))
  · rw [ite_eq_right F] at K
    rw [Bool.and_eq_true] at K
    obtain ⟨L,H⟩ := K
    have W : labelOK n a b c (k/n-1) (k%n) := of_decide_eq_true L
    have E := V (k/n-1) (by have ⟨A,B,_,_⟩ := W; omega)
    have F := V (k%n) W.2.1
    have D := upper_negative s S _ _ (score_sound S O A B C E F) (of_decide_eq_true H)
    exact ⟨k/n-1,k%n,W,negative_score_cut _ _ _ _ _ _ x y NN NE h1 h2 h3 h4 D⟩

theorem row_sound {s : Int} (S : 0<s) (n : Nat) (T : Array Vec) (P : Nat→ComplexPair R)
    (C : ∀ i<n,Covers s (boxAt T i) (P i))
    (a b : Nat) (ha : a<b) (V : Array Nat)
    (K : checkRow s n T a b V=true) :
    ∀ c : Nat,b<c→c<n→CutOrSingle n P a b c := by
  intro c bc cn
  unfold checkRow at K
  rw [Bool.and_eq_true] at K
  obtain ⟨L,Q⟩ := K
  have D : V.size=n-b-1 := of_decide_eq_true L
  let j := c-b-1
  have J : j<V.size := by unfold j; omega
  have E : b+1+j=c := by unfold j; omega
  have G := List.all_eq_true.mp Q j (List.mem_range.mpr J)
  rw [E] at G
  exact sound S n T P C a b c (V[j]?.getD 1) (by omega) (by omega) cn G


def verifyBlock (s : Int) (n first : Nat) (T : Array Vec) (M : Array (Array (Array Nat))) : Bool :=
  (List.range M.size).all (fun k=>
    let a := first+k
    let rows := M[k]?.getD #[]
    (List.range n).all (fun b=> if a<b then checkRow s n T a b (rows[b]?.getD #[]) else true))

theorem block_sound {s : Int} (S : 0<s) (n first : Nat)
    (T : Array Vec) (P : Nat→ComplexPair R)
    (C : ∀ i<n,Covers s (boxAt T i) (P i))
    (M : Array (Array (Array Nat))) (K : verifyBlock s n first T M=true)
    (a b c : Nat) (L : first≤a) (U : a<first+M.size)
    (ab : a<b) (bc : b<c) (cn : c<n) : CutOrSingle n P a b c := by
  let j := a-first
  have J : j<M.size := by unfold j; omega
  have Q := List.all_eq_true.mp K j (List.mem_range.mpr J)
  have A : first+j=a := by unfold j; omega
  dsimp only at Q
  rw [A] at Q
  have E := List.all_eq_true.mp Q b (List.mem_range.mpr (by omega))
  rw [ite_eq_left ab] at E
  exact row_sound S n T P C a b ab _ E c bc cn

open CoordinateTape in
theorem covers_array {s q : Int} (S : 0<s*q) (Q : 0<q)
    (P : Int→R×R) (O : P 0=(1,0)) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (G : Vec) (H : Covers (s*q) G (asPoint (P 1))) (T : Array Vec) (n : Nat)
    (E : (vertices s q G n).toArray=T) (i : Nat) (I : i<n) :
    Covers s (boxAt T i) (asPoint (P (2*(i:Int)))) := by
  rw [←E]
  have L : i<(vertices s q G n).length := by rwa [vertices_length]
  unfold boxAt
  rw [List.getElem?_toArray,List.getElem?_eq_getElem L]
  exact phase_vertex_sound S Q P O A H n i (List.getElem?_eq_getElem L)

end A359009.CanonicalRowReplay
