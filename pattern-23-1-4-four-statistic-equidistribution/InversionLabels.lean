import InversionFibers

namespace PoweredCatalan.InversionGrowth

def Used (n : Nat) (e : Seq) (a : Nat) : Prop := ∃ i<n, e i=a

/-- Positive old values shift simultaneously, including exact unused sets. -/
theorem used_shift (n : Nat) (e : Seq) (pm : Nat → Bool) (x : Nat) (hx : 0<x) :
    Used (n+1) (grow e pm) (x+1) ↔ Used n e x := by
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => simp [grow] at he
    | succ i =>
      refine ⟨i,by omega,?_⟩
      by_cases h0 : e i=0
      · cases hb : pm i <;> simp [grow,growTail,h0,hb] at he
        omega
      · simpa [grow,growTail,h0] using he
  · rintro ⟨i,hi,he⟩
    exact ⟨i+1,by omega,by simp [grow,growTail,he,show x≠0 by omega]⟩

theorem used_one (n : Nat) (e : Seq) (pm : Nat → Bool) :
    Used (n+1) (grow e pm) 1 ↔ ∃ i<n, e i=0 ∧ pm i=true := by
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => simp [grow] at he
    | succ i =>
      by_cases h0 : e i=0
      · exact ⟨i,by omega,h0,by simpa [grow,growTail,h0] using he⟩
      · simp [grow,growTail,h0] at he
  · rintro ⟨i,hi,h0,hp⟩
    exact ⟨i+1,by omega,by simp [grow,growTail,h0,hp]⟩

/-- With zero-based positions, a shifted maximal position can be inherited
from an original positive maximal value or arise by promoting the first zero. -/
theorem maximal_shift (e : Seq) (pm : Nat → Bool) (i : Nat) :
    grow e pm (i+1) = i+1 ↔
      (e i=i ∧ 0<i) ∨ (i=0 ∧ e i=0 ∧ pm i=true) := by
  by_cases h0 : e i=0
  · cases hp : pm i
    · simp [grow,growTail,h0,hp]
      omega
    · simp [grow,growTail,h0,hp]
      omega
  · simp [grow,growTail,h0]
    omega

theorem first_zero_rank (n : Nat) (e : Seq) (hn : 0<n) (h0 : e 0=0) :
    zeroAt n e 0 = 0 := by
  obtain ⟨i,hi,he⟩ := zeroAt_surj n e 0 ((mem_zeros n e 0).mpr ⟨hn,h0⟩)
  by_cases z : i=0
  · subst i; exact he
  · have h1 : 0<(zeros n e).length := by omega
    have h2 := (zeroAt_lt n e 0 i h1 hi).mpr (by omega)
    omega

theorem markFor_first_zero (n : Nat) (e : Seq) (a b : Nat)
    (hn : 0<n) (h0 : e 0=0)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    markFor n e a b 0=true ↔ a=0 := by
  have rank := markFor_ordered n e a b 0 (by omega)
  unfold orderedMask at rank
  rw [first_zero_rank n e hn h0] at rank
  rw [rank]
  omega

/-- The actual maximum-index predicate for a nonempty legal old inversion
sequence: old positive maximal indices shift, and index 1 appears iff the
first old zero is chosen. Index 0 is always maximal. -/
theorem maximal_markFor (n : Nat) (e : Seq) (a b : Nat) (i : Nat)
    (hn : 0<n) (h0 : e 0=0)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    grow e (markFor n e a b) (i+1) = i+1 ↔
      (e i=i ∧ 0<i) ∨ (i=0 ∧ a=0) := by
  rw [maximal_shift]
  by_cases he : i=0
  · subst i; simp [h0,markFor_first_zero n e a b hn h0 hab hb]
  · simp [he]

end PoweredCatalan.InversionGrowth
