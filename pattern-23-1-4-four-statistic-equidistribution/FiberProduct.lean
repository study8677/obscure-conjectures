import Std

namespace PoweredCatalan.FiberProduct

theorem flatmap_congr {A B : Type} (f g : A → List B) (xs : List A)
    (h : ∀ a ∈ xs, (f a).Perm (g a)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append (ih (fun y hy => h y (by simp [hy])))

def productMap {A B C : Type} (out : A → B → C) (left : List A) (right : List B) : List C :=
  left.flatMap fun a => right.map (out a)

theorem productMap_perm {A B C : Type} (out : A → B → C)
    {left left' : List A} {right right' : List B}
    (hl : left.Perm left') (hr : right.Perm right') :
    (productMap out left right).Perm (productMap out left' right') := by
  unfold productMap
  exact (hl.flatMap_right (fun a => right.map (out a))).trans
    (flatmap_congr _ _ _ (fun a _ => hr.map (out a)))

structure WeightedMark where
  score : Nat
  marks : List Nat
  deriving DecidableEq, Repr

def truncatedScore (d : Nat) (a : WeightedMark) : Nat :=
  a.score - (a.marks.filter fun j => j ≤ d).length

def weakCombine (d : Nat) (lift : Nat → Nat) (u v : WeightedMark) : WeightedMark :=
  ⟨truncatedScore d u + v.score, v.marks.map lift⟩

def strongCombine (d : Nat) (u : WeightedMark) (rightWeight : Nat) : Nat :=
  truncatedScore d u + rightWeight

/-- Case R is nonempty; the right-mark set is all inherited from R.
The inputs are exact fiber histograms, with no root degree in the left fiber. -/
theorem weak_step (d : Nat) (lift : Nat → Nat)
    {a a' b b' : List WeightedMark}
    (leftWeak : a.Perm a') (rightWeak : b.Perm b') :
    (productMap (weakCombine d lift) a b).Perm
      (productMap (weakCombine d lift) a' b') :=
  productMap_perm _ leftWeak rightWeak

/-- Case R is nonempty and its degree (not its marks) is conditioned on. -/
theorem strong_step (d : Nat)
    {a a' : List WeightedMark} {b b' : List Nat}
    (leftWeak : a.Perm a') (rightStrong : b.Perm b') :
    (productMap (strongCombine d) a b).Perm
      (productMap (strongCombine d) a' b') :=
  productMap_perm _ leftWeak rightStrong

def wrapOne (a : WeightedMark) : WeightedMark :=
  ⟨a.score+1, 1 :: a.marks.map Nat.succ⟩

theorem weak_wrap {a a' : List WeightedMark} (h : a.Perm a') :
    (a.map wrapOne).Perm (a'.map wrapOne) :=
  h.map _

theorem strong_wrap {a a' : List WeightedMark} (h : a.Perm a') :
    (a.map fun a => (wrapOne a).score).Perm (a'.map fun a => (wrapOne a).score) :=
  h.map _

end PoweredCatalan.FiberProduct
