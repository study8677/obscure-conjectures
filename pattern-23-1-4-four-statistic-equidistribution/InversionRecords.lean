import InversionGrowth

namespace PoweredCatalan.InversionGrowth

def SuffixMin (n : Nat) (e : Seq) (i : Nat) : Prop :=
  ∀ j, i<j → j<n → e i < e j

def LastZero (n : Nat) (e : Seq) (i : Nat) : Prop :=
  e i = 0 ∧ ∀ j, i<j → j<n → e j ≠ 0

theorem suffix_succ_iff_tail (n : Nat) (e : Seq) (pm : Nat → Bool) (i : Nat) :
    SuffixMin (n+1) (grow e pm) (i+1) ↔ SuffixMin n (growTail e pm) i := by
  constructor
  · intro h j hj hk
    exact h (j+1) (by omega) (by omega)
  · intro h j hj hk
    have he : j=(j-1)+1 := by omega
    rw [he]
    exact h (j-1) (by omega) (by omega)

theorem positive_suffix_iff (n : Nat) (e : Seq) (pm : Nat → Bool) (i : Nat)
    (hi : e i ≠ 0) :
    SuffixMin (n+1) (grow e pm) (i+1) ↔ SuffixMin n e i := by
  rw [suffix_succ_iff_tail]
  constructor
  · intro h j hj hk
    have hnew := h j hj hk
    unfold growTail at hnew
    rw [ite_eq_right hi] at hnew
    by_cases hz : e j=0
    · rw [ite_eq_left hz] at hnew
      cases b : pm j <;> simp [b] at hnew
    · rw [ite_eq_right hz] at hnew
      omega
  · intro h j hj hk
    have hold := h j hj hk
    have hz : e j ≠ 0 := by omega
    simpa [growTail,hi,hz] using hold

theorem promoted_suffix_iff (n : Nat) (e : Seq) (pm : Nat → Bool) (i : Nat)
    (hzi : e i=0) (hpi : pm i=true) :
    SuffixMin (n+1) (grow e pm) (i+1) ↔ LastZero n e i := by
  rw [suffix_succ_iff_tail]
  constructor
  · intro h
    refine ⟨hzi, ?_⟩
    intro j hj hk hzj
    have hh := h j hj hk
    cases b : pm j <;> simp [growTail,hzi,hpi,hzj,b] at hh
  · rintro ⟨_,h⟩ j hj hk
    have hzj := h j hj hk
    simp [growTail,hzi,hpi,hzj]
    omega

theorem retained_zero_suffix_iff (n : Nat) (e : Seq) (i : Nat) (hi : e i=0) :
    SuffixMin n e i ↔ LastZero n e i := by
  unfold SuffixMin LastZero
  constructor
  · intro h
    exact ⟨hi, fun j hj hk hn => by have h0 := h j hj hk; omega⟩
  · rintro ⟨_,h⟩ j hj hk
    have h0 := h j hj hk
    omega

theorem lastZero_unique (n : Nat) (e : Seq) (i j : Nat)
    (hi : i<n) (hj : j<n) (a : LastZero n e i) (b : LastZero n e j) :
    i=j := by
  by_cases c : i<j
  · exact False.elim (a.2 j c hj b.1)
  · by_cases d : j<i
    · exact False.elim (b.2 i d hi a.1)
    · omega

/-- Original positive right minima and the one possible promoted last zero
are exactly the new positive right minima, with no other changes. -/
theorem new_positive_suffix (n : Nat) (e : Seq) (pm : Nat → Bool) (i : Nat) :
    (0 < grow e pm (i+1) ∧ SuffixMin (n+1) (grow e pm) (i+1)) ↔
    ((0<e i ∧ SuffixMin n e i) ∨ (pm i = true ∧ LastZero n e i)) := by
  by_cases hz : e i = 0
  · cases hp : pm i
    · simp [grow,growTail,hz,hp]
    · rw [promoted_suffix_iff n e pm i hz hp]
      simp [grow,growTail,hz,hp]
  · rw [positive_suffix_iff n e pm i hz]
    have hh : 0<e i := by omega
    simp only [grow,growTail,ite_eq_right hz, Nat.zero_lt_succ,true_and,hh]
    apply Iff.symm
    constructor
    · rintro (h | ⟨_,h⟩)
      · exact h
      · exact False.elim (hz h.1)
    · exact Or.inl

/-- The last zero always exists when at least one in-range zero exists. -/
theorem lastZero_exists (n : Nat) (e : Seq)
    (w : ∃ i, i<n ∧ e i=0) : ∃ i, i<n ∧ LastZero n e i := by
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := w; omega
  | succ n ih =>
    by_cases h : e n = 0
    · exact ⟨n,by omega, h, fun j hj hJ => by omega⟩
    · have w' : ∃ i, i<n ∧ e i=0 := by
        obtain ⟨i,hi,he⟩ := w
        have hh : i≠n := by intro hs; apply h; simpa [hs] using he
        exact ⟨i,by omega,he⟩
      obtain ⟨i,hi,hi0,hj⟩ := ih w'
      refine ⟨i,by omega,hi0,?_⟩
      intro j hc hJ
      by_cases hh : j=n
      · simpa [hh] using h
      · exact hj j hc (by omega)

end PoweredCatalan.InversionGrowth
