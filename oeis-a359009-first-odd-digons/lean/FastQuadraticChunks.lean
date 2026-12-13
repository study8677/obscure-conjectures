import FastReducedQuadratic
namespace A359009.FastQuadraticChunks
open Lean.Grind Std FastReducedQuadratic CanonicalRunReplay

noncomputable def checkPrefix (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) (a : Nat) :
    Nat→Rows→Bool
  | _,[]=>true
  | b,row::tail=>
    (if a<b ∧ firstLabel a b<pastLabel n a b then
      checkTo s n (pastLabel n a b) T A a b (firstLabel a b) row else true) &&
      checkPrefix s n T A a (b+1) tail

theorem checkRows_append (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special)
    (a b : Nat) (L R : Rows) :
    checkRows s n T A a b (L++R)= (checkPrefix s n T A a b L && checkRows s n T A a (b+L.length) R) := by
  induction L generalizing b with
  | nil => simp [checkPrefix]
  | cons z zs ih =>
    simp only [List.cons_append, checkRows, checkPrefix, ih]
    rw [show b+(z::zs).length=b+1+zs.length by simp; omega]
    exact (Bool.and_assoc _ _ _).symm

theorem empty_prefix (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special)
    (a b k : Nat) (H : b+k≤a+1) :
    checkPrefix s n T A a b (List.replicate k [])=true := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,checkPrefix]
    rw [ite_eq_right (show ¬(a<b ∧ firstLabel a b<pastLabel n a b) by omega),Bool.true_and]
    exact ih (b+1) (by omega)

theorem empty_suffix (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special)
    (a b k : Nat) (H : n+1≤b+b) (K : b+k=n) :
    checkRows s n T A a b (List.replicate k [])=true := by
  induction k generalizing b with
  | zero =>
    simp only [List.replicate_zero,checkRows,decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [List.replicate_succ,checkRows]
    rw [ite_eq_right (show ¬(a<b ∧ firstLabel a b<pastLabel n a b) by
      unfold firstLabel pastLabel
      omega),Bool.true_and]
    exact ih (b+1) (by omega) (by omega)

end A359009.FastQuadraticChunks
