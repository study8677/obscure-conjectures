import RangeTree
import SignedPairInterval

namespace A359009.FastReducedSigned
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open A359009.IntegerCensusBridge A359009.DigonCutCertificate A359009.RadicalPower

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def scanSpan (_s : Int) (n : Nat) (T : RangeTree.Tree) (a b l h k : Nat) : Bool :=
  let O := RangeTree.get T 0
  let A := RangeTree.get T a
  let B := RangeTree.get T b
  let C := RangeTree.query T l h
  let N := nbox O A B C
  decide (0<(SignedPairInterval.rawDot N N).lo) &&
  if k=0 then decide ((SignedPairInterval.rawDisc O A B C).hi≤0)
  else
    let e := k/n-1
    let f := k%n
    decide (windowLabel n a b l h e f) &&
    decide ((SignedPairInterval.rawScore O A B C (RangeTree.get T e) (RangeTree.get T f)).hi<0)

theorem scan_span_sound {s : Int} (S : 0<s) (n : Nat) (T : RangeTree.Tree) (P : Nat→ComplexPair R)
    (V : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (Z : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (a b l h k : Nat) (ha : a<n) (hb : b<n)
    (K : scanSpan s n T a b l h k=true) (c : Nat) (cl : l≤c) (ch : c<h) (cn : c<n) :
    CutOrSingle n P a b c := by
  have O := V 0 (by omega)
  have A := V a ha
  have B := V b hb
  have C := RangeTree.query_sound T Wf s P (fun i I=>V i (by omega)) l h c cl ch (by omega)
  unfold scanSpan at K
  dsimp only at K
  rw [Bool.and_eq_true] at K
  obtain ⟨J,K⟩ := K
  have S2 : 0<s*s := Int.mul_pos S S
  have S4 : 0<(s*s)*(s*s) := Int.mul_pos S2 S2
  have S8 : 0<((s*s)*(s*s))*((s*s)*(s*s)) := Int.mul_pos S4 S4
  have NN := lower_pos S2 (SignedPairInterval.norm_sound s (normal_sound O A B C)) (of_decide_eq_true J)
  intro x y NE h1 h2 h3 h4
  by_cases F : k=0
  · rw [ite_eq_left F] at K
    have D := upper_nonpos S4 (SignedPairInterval.disc_sound s O A B C) (of_decide_eq_true K)
    exact False.elim (NE (excludes_two_crossings _ _ _ _ _ _ NN h1 h2 h3 h4 D))
  · rw [ite_eq_right F,Bool.and_eq_true] at K
    obtain ⟨L,H⟩ := K
    have W : windowLabel n a b l h (k/n-1) (k%n) := of_decide_eq_true L
    have E := V (k/n-1) (by have ⟨A,B,_,_⟩ := W; omega)
    have F := V (k%n) W.2.1
    have D := upper_negative _ S8 _ _ (SignedPairInterval.score_sound s O A B C E F) (of_decide_eq_true H)
    refine ⟨k/n-1,k%n,⟨W.1,W.2.1,W.2.2.1,?_⟩,negative_score_cut _ _ _ _ _ _ x y NN NE h1 h2 h3 h4 D⟩
    intro L'
    obtain ⟨I,J⟩ := Prod.mk.inj L'
    rcases W.2.2.2 with P|P|P <;> omega
abbrev Special := Nat→Nat→Nat→Bool
abbrev Rows := List (List (Nat×Nat))

def checkTo (s : Int) (n stop : Nat) (T : RangeTree.Tree) (A : Special) (a b : Nat) :
    Nat→List (Nat×Nat)→Bool
  | l,[] => decide (l=stop)
  | l,(h,k)::rest =>
    (decide (l<h∧h≤stop) &&
      (if k=1 then decide (h=l+1) && A a b l else scanSpan s n T a b l h k)) &&
      checkTo s n stop T A a b h rest

theorem checkTo_sound {s : Int} (S : 0<s) (n stop : Nat) (T : RangeTree.Tree)
    (P : Nat→ComplexPair R) (C : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (size : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (A : Special) (a b : Nat) (ha : a<n) (hb : b<n)
    (L : List (Nat×Nat)) (l : Nat) (K : checkTo s n stop T A a b l L=true)
    (c : Nat) (cl : l≤c) (cn : c<n) (cs : c<stop) :
    A a b c=true∨CutOrSingle n P a b c := by
  induction L generalizing l with
  | nil =>
    simp only [checkTo,decide_eq_true_eq] at K
    omega
  | cons V L ih =>
    rcases V with ⟨h,k⟩
    simp only [checkTo,Bool.and_eq_true,decide_eq_true_eq] at K
    obtain ⟨⟨_,J⟩,K⟩ := K
    by_cases ch : c<h
    · by_cases H : k=1
      · rw [ite_eq_left H,Bool.and_eq_true] at J
        have E : h=l+1 := of_decide_eq_true J.1
        have F : c=l := by omega
        exact Or.inl (F.symm ▸ J.2)
      · rw [ite_eq_right H] at J
        exact Or.inr (scan_span_sound S n T P C size Wf a b l h k ha hb J c cl ch cn)
    · exact ih h K (by omega)

def checkRows (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) (a : Nat) :
    Nat→Rows→Bool
  | b,[]=>decide (b=n)
  | b,row::tail=>
    (if a<b ∧ firstLabel a b<pastLabel n a b then
        checkTo s n (pastLabel n a b) T A a b (firstLabel a b) row else true) &&
      checkRows s n T A a (b+1) tail

theorem rows_sound {s : Int} (S : 0<s) (n : Nat) (T : RangeTree.Tree) (P : Nat→ComplexPair R)
    (C : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (size : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (A : Special) (a : Nat) (rows : Rows) (b0 : Nat) (K : checkRows s n T A a b0 rows=true)
    (b c : Nat) (B : b0≤b) (ab : a<b) (bc : b<c) (cn : c<n)
    (lc : firstLabel a b≤c) (uc : c<pastLabel n a b) : A a b c=true∨CutOrSingle n P a b c := by
  induction rows generalizing b0 with
  | nil =>
    simp only [checkRows,decide_eq_true_eq] at K
    omega
  | cons row tail ih =>
    simp only [checkRows,Bool.and_eq_true] at K
    by_cases E : b=b0
    · subst b
      have F : a<b0∧firstLabel a b0<pastLabel n a b0 := ⟨ab,by omega⟩
      have G := K.1
      rw [ite_eq_left F] at G
      exact checkTo_sound S n _ T P C size Wf A a b0 (by omega) (by omega) row _ G c lc cn uc
    · exact ih (b0+1) K.2 (by omega)

def checkBlocks (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) :
    Nat→List Rows→Bool
  | _,[]=>true
  | a,row::tail=>checkRows s n T A a 0 row && checkBlocks s n T A (a+1) tail

theorem blocks_sound {s : Int} (S : 0<s) (n : Nat) (T : RangeTree.Tree) (P : Nat→ComplexPair R)
    (C : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (size : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (A : Special) (rows : List Rows) (a0 : Nat) (K : checkBlocks s n T A a0 rows=true)
    (a b c : Nat) (L : a0≤a) (U : a<a0+rows.length) (ab : a<b) (bc : b<c) (cn : c<n)
    (lc : firstLabel a b≤c) (uc : c<pastLabel n a b) : A a b c=true∨CutOrSingle n P a b c := by
  induction rows generalizing a0 with
  | nil =>
    simp only [List.length_nil] at U
    omega
  | cons row tail ih =>
    simp only [checkBlocks,Bool.and_eq_true] at K
    simp only [List.length_cons] at U
    by_cases E : a=a0
    · subst a
      exact rows_sound S n T P C size Wf A a0 row 0 K.1 b c (by omega) ab bc cn lc uc
    · exact ih (a0+1) K.2 (by omega) (by omega)

end A359009.FastReducedSigned
