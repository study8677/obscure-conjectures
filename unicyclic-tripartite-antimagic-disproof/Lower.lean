import Std

namespace AntimagicTriangle

def floorSum (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a + floorSum (a+1) n

theorem sorted_sum_bound {l : List Nat} (a : Nat)
    (hs : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, a ≤ x) :
    floorSum a l.length ≤ l.sum := by
  induction l generalizing a with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp hs
    have hax := hb x (by simp)
    have ht : ∀ y ∈ xs, a+1 ≤ y := by
      intro y hy
      have := hx y hy
      omega
    have := ih (a+1) hs ht
    simp only [List.length_cons, floorSum, List.sum_cons]
    omega

theorem perm_sum {l k : List Nat} (h : l.Perm k) : l.sum = k.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem distinct_sum_bound {l : List Nat} (a : Nat)
    (hd : l.Nodup) (hb : ∀ x ∈ l, a ≤ x) :
    floorSum a l.length ≤ l.sum := by
  let cmp (x y : Nat) := decide (x ≤ y)
  let k := l.mergeSort cmp
  have hp : k.Perm l := List.mergeSort_perm l cmp
  have hs : k.Pairwise (fun x y => cmp x y = true) :=
    List.pairwise_mergeSort (by intro x y z; simp [cmp]; omega)
      (by intro x y; simp [cmp]; omega) l
  have hdk := hp.nodup_iff.mpr hd
  have hlt : k.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hs ⊢
    change k.Pairwise (· ≠ ·) at hdk
    rw [List.pairwise_iff_getElem] at hdk
    intro i j hi hj hij
    have he := hs i j hi hj hij
    simp [cmp] at he
    have hn := hdk i j hi hj hij
    omega
  have hk := sorted_sum_bound a hlt (fun x hx => hb x (hp.mem_iff.mp hx))
  rwa [hp.length_eq, perm_sum hp] at hk

end AntimagicTriangle
