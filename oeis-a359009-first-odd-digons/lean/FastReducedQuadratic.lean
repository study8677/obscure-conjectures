import QuadraticSpanReplay
import FastReducedSquare
import ReducedBoolBounds
import FastReducedFactored
import ReducedSquareBounds
import FastReducedSigned
import RangeTree
import SignedPairInterval

namespace A359009.FastReducedQuadratic
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open A359009.IntegerCensusBridge A359009.DigonCutCertificate A359009.RadicalPower

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

open SignedPairInterval RawSignedProduct ReducedSquareBounds ReducedBoolBounds

noncomputable def scanSpan (s : Int) (n : Nat) (T : RangeTree.Tree) (a b l h k : Nat) : Bool :=
  if QuadraticSpanReplay.offset n≤k then
    QuadraticSpanReplay.altSpan n T a b l h (k-QuadraticSpanReplay.offset n)
  else
    FastReducedBool.scanSpan s n T a b l h k

theorem scan_span_sound {s : Int} (S : 0<s) (n : Nat) (T : RangeTree.Tree) (P : Nat→ComplexPair R)
    (V : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (Z : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (a b l h k : Nat) (ha : a<n) (hb : b<n)
    (K : scanSpan s n T a b l h k=true) (c : Nat) (cl : l≤c) (ch : c<h) (cn : c<n) :
    CutOrSingle n P a b c := by
  by_cases H : QuadraticSpanReplay.offset n≤k
  · rw [scanSpan,ite_eq_left H] at K
    exact QuadraticSpanReplay.altSpan_sound S n T P V Z Wf a b l h _ ha hb K c cl ch cn
  · rw [scanSpan,ite_eq_right H] at K
    exact FastReducedBool.scan_span_sound S n T P V Z Wf a b l h k ha hb K c cl ch cn

abbrev Special := Nat→Nat→Nat→Bool
abbrev Rows := List (List (Nat×Nat))

noncomputable def checkTo (s : Int) (n stop : Nat) (T : RangeTree.Tree) (A : Special) (a b : Nat) :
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

noncomputable def checkRows (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) (a : Nat) :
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

noncomputable def checkBlocks (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) :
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

end A359009.FastReducedQuadratic
