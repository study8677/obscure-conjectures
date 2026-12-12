import Std

namespace PoweredCatalan.InversionGrowth

abbrev Seq := Nat → Nat

def Bounded (n : Nat) (e : Seq) : Prop := ∀ i, i<n → e i ≤ i

def Avoid (n : Nat) (e : Seq) : Prop :=
  ∀ i j k, i<j → j<k → k<n → e i = e j → e j ≤ e k

def growTail (e : Seq) (pm : Nat → Bool) (i : Nat) : Nat :=
  if e i = 0 then (pm i).toNat else e i+1

def grow (e : Seq) (pm : Nat → Bool) : Seq
  | 0 => 0
  | i+1 => growTail e pm i

def shrink (f : Seq) (i : Nat) : Nat := f (i+1)-1

def recoverMarks (f : Seq) (i : Nat) : Bool := f (i+1) == 1

def Legal (n : Nat) (e : Seq) (pm : Nat → Bool) : Prop :=
  ∀ i j k, i<j → j<k → k<n →
    e i = 0 → e j = 0 → e k = 0 → pm i = true → pm j = true → pm k = true

theorem growTail_bounds (e : Seq) (pm : Nat → Bool) (i : Nat) :
    e i ≤ growTail e pm i ∧ growTail e pm i ≤ e i+1 := by
  unfold growTail
  split
  · rename_i h
    cases pm i <;> simp [h]
  · omega

theorem shrink_grow (e : Seq) (pm : Nat → Bool) :
    shrink (grow e pm) = e := by
  funext i
  simp only [shrink,grow,growTail]
  split
  · rename_i h
    cases pm i <;> simp [h]
  · simp

theorem grow_shrink (f : Seq) (h : f 0 = 0) :
    grow (shrink f) (recoverMarks f) = f := by
  funext i
  cases i with
  | zero => simp [grow,h]
  | succ i =>
    simp only [grow,growTail,shrink,recoverMarks]
    by_cases hh : f (i+1) = 0
    · simp [hh]
    by_cases hk : f (i+1) = 1
    · simp [hk]
    have sub : f (i+1)-1 ≠ 0 := by omega
    simp [sub]
    omega

theorem bounded_grow (n : Nat) (e : Seq) (pm : Nat → Bool) (h : Bounded n e) :
    Bounded (n+1) (grow e pm) := by
  intro i hi
  cases i with
  | zero => simp [grow]
  | succ i =>
    change growTail e pm i ≤ i+1
    have h1 := h i (by omega)
    have h2 := (growTail_bounds e pm i).2
    omega

theorem bounded_shrink (n : Nat) (f : Seq) (h : Bounded (n+1) f) :
    Bounded n (shrink f) := by
  intro i hi
  have h1 := h (i+1) (by omega)
  unfold shrink
  omega

theorem avoid_grow (n : Nat) (e : Seq) (pm : Nat → Bool)
    (old : Avoid n e) (legal : Legal n e pm) : Avoid (n+1) (grow e pm) := by
  intro i j k hi hj hk he
  cases i with
  | zero =>
    have hz : grow e pm j = 0 := he.symm
    simp [hz]
  | succ i =>
    have hJ : j = (j-1)+1 := by omega
    have hK : k = (k-1)+1 := by omega
    have hj0 : i<j-1 := by omega
    have hk0 : j-1<k-1 := by omega
    have hn : k-1<n := by omega
    rw [hJ] at he ⊢
    rw [hK]
    simp only [grow] at he ⊢
    by_cases hzi : e i = 0
    · by_cases hzj : e (j-1) = 0
      · by_cases hzk : e (k-1) = 0
        · cases bi : pm i <;> cases bj : pm (j-1)
          · simp [growTail,hzj,bj]
          · simp [growTail,hzi,hzj,bi,bj] at he
          · simp [growTail,hzi,hzj,bi,bj] at he
          · have bk := legal i (j-1) (k-1) hj0 hk0 hn hzi hzj hzk bi bj
            simp [growTail,hzj,hzk,bj,bk]
        · cases bj : pm (j-1) <;> simp [growTail,hzj,hzk,bj]
      · cases bi : pm i <;> simp [growTail,hzi,hzj,bi] at he <;> omega
    · by_cases hzj : e (j-1) = 0
      · cases bj : pm (j-1) <;> simp [growTail,hzi,hzj,bj] at he <;> omega
      · have he' : e i = e (j-1) := by simpa [growTail,hzi,hzj] using he
        have hk' := old i (j-1) (k-1) hj0 hk0 hn he'
        have hzk : e (k-1) ≠ 0 := by omega
        simpa [growTail,hzj,hzk] using hk'

theorem legal_of_avoid_grow (n : Nat) (e : Seq) (pm : Nat → Bool)
    (h : Avoid (n+1) (grow e pm)) : Legal n e pm := by
  intro i j k hi hj hk hie hje hke mpi mpj
  cases mpk : pm k
  · have h1 := h (i+1) (j+1) (k+1) (by omega) (by omega) (by omega)
    simp [grow,growTail,hie,hje,hke,mpi,mpj,mpk] at h1
  · rfl

theorem avoid_shrink (n : Nat) (f : Seq) (h : Avoid (n+1) f) :
    Avoid n (shrink f) := by
  intro i j k hi hj hk he
  unfold shrink at he ⊢
  by_cases hz : f (j+1) ≤ 1
  · omega
  · have h1 : f (i+1) = f (j+1) := by omega
    have h2 := h (i+1) (j+1) (k+1) (by omega) (by omega) (by omega) h1
    omega

/-- Positions index the raw 110 avoidance predicate; all lengths and
    inversion-table bounds are part of this decomposition statement. -/
theorem complete_growth_iff (n : Nat) (f : Seq) :
    (Bounded (n+1) f ∧ Avoid (n+1) f) ↔
    (f 0 = 0 ∧ Bounded n (shrink f) ∧ Avoid n (shrink f) ∧
     Legal n (shrink f) (recoverMarks f)) := by
  constructor
  · rintro ⟨hb,ha⟩
    have h0 : f 0 = 0 := by have hh := hb 0 (by omega); omega
    refine ⟨h0,bounded_shrink n f hb,avoid_shrink n f ha,?_⟩
    apply legal_of_avoid_grow
    rwa [grow_shrink f h0]
  · rintro ⟨h0,hb,ha,hl⟩
    rw [← grow_shrink f h0]
    exact ⟨bounded_grow n _ _ hb,avoid_grow n _ _ ha hl⟩

end PoweredCatalan.InversionGrowth
