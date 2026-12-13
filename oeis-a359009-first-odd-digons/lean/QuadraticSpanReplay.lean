import QuadraticCutInterval
import ReducedBoolLabels

namespace A359009.QuadraticSpanReplay
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open IntegerCensusBridge DigonCutCertificate RadicalPower
open ReducedBoolBounds ReducedBoolLabels QuadraticCutInterval QuadraticCutForm
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def offset (n : Nat) := n*(n+1)

noncomputable def altSpan (n : Nat) (T : RangeTree.Tree) (a b l h k : Nat) : Bool :=
  let O := RangeTree.get T 0
  let A := RangeTree.get T a
  let B := RangeTree.get T b
  let C := RangeTree.query T l h
  let e := k/n-1
  let f := k%n
  let E := RangeTree.get T e
  let F := RangeTree.get T f
  (Int.blt' 0 (normBool (nbox O A B C)).lo && label n a b l h e f) &&
    Int.blt' (quadraticBox O A B C E F).hi 0

theorem altSpan_sound {s : Int} (S : 0<s) (n : Nat) (T : RangeTree.Tree)
    (P : Nat→ComplexPair R) (V : ∀ i<n,Covers s (RangeTree.get T i) (P i))
    (Z : RangeTree.size T=n) (Wf : RangeTree.wf T)
    (a b l h k : Nat) (ha : a<n) (hb : b<n)
    (K : altSpan n T a b l h k=true) (c : Nat) (cl : l≤c) (ch : c<h) (cn : c<n) :
    CutOrSingle n P a b c := by
  have O := V 0 (by omega)
  have A := V a ha
  have B := V b hb
  have C := RangeTree.query_sound T Wf s P (fun i I=>V i (by omega)) l h c cl ch (by omega)
  simp only [altSpan,Bool.and_eq_true,Int.blt'_eq_true,label_eq,decide_eq_true_eq] at K
  obtain ⟨⟨N,L⟩,K⟩ := K
  have S2 : 0<s*s := Int.mul_pos S S
  have S3 : 0<(s*s)*s := Int.mul_pos S2 S
  have S6 : 0<((s*s)*s)*((s*s)*s) := Int.mul_pos S3 S3
  have NN := lower_pos S2 (fastNorm_sound s (normal_sound O A B C)) N
  have E := V (k/n-1) (by have ⟨I,J,_,_⟩ := L; omega)
  have F := V (k%n) L.2.1
  have D := upper_negative _ S6 _ _ (quadraticBox_sound s O A B C E F) K
  intro x y NE h1 h2 h3 h4
  refine ⟨k/n-1,k%n,⟨L.1,L.2.1,L.2.2.1,?_⟩,
    quadratic_negative_cut _ _ _ _ _ _ x y NN NE h1 h2 h3 h4 D⟩
  intro Same
  obtain ⟨I,J⟩ := Prod.mk.inj Same
  rcases L.2.2.2 with X|X|X <;> omega

end A359009.QuadraticSpanReplay
