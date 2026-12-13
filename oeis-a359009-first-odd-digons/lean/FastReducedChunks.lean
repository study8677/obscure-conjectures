import FastReduced
namespace A359009.FastReducedChunks
open Lean.Grind Std FastReduced CanonicalRunReplay

def checkPrefix (s : Int) (n : Nat) (T : RangeTree.Tree) (A : Special) (a : Nat) :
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

end A359009.FastReducedChunks
