import ZeroOrder

namespace PoweredCatalan.InversionGrowth

def suffixTest (n : Nat) (e : Seq) (i : Nat) : Bool :=
  (List.range n).all fun j => decide (i<j → e i < e j)

def posTest (n : Nat) (e : Seq) (i : Nat) : Bool :=
  decide (0<e i) && suffixTest n e i

def zeroTest (n : Nat) (e : Seq) (i : Nat) : Bool :=
  (e i == 0) && suffixTest n e i

theorem suffix_test_iff (n : Nat) (e : Seq) (i : Nat) :
    suffixTest n e i = true ↔ SuffixMin n e i := by
  simp only [suffixTest,List.all_eq_true,List.mem_range,decide_eq_true_eq,SuffixMin]
  exact ⟨fun h j hi hj => h j hj hi, fun h j hj hi => h j hi hj⟩

theorem pos_test_iff (n : Nat) (e : Seq) (i : Nat) :
    posTest n e i = true ↔ 0<e i ∧ SuffixMin n e i := by
  simp only [posTest,Bool.and_eq_true,decide_eq_true_eq,suffix_test_iff]

theorem zero_test_iff (n : Nat) (e : Seq) (i : Nat) :
    zeroTest n e i = true ↔ LastZero n e i := by
  simp only [zeroTest,Bool.and_eq_true,beq_iff_eq,suffix_test_iff]
  exact ⟨fun h => (retained_zero_suffix_iff n e i h.1).mp h.2,
    fun h => ⟨h.1,(retained_zero_suffix_iff n e i h.1).mpr h⟩⟩

theorem count_disjoint {A : Type} (a b : A → Bool) (s : List A)
    (h : ∀ x ∈ s, a x = true → b x = false) :
    s.countP (fun x => a x || b x) = s.countP a + s.countP b := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have h1 : a x = true → b x = false := h x (by simp)
    have ht : ∀ y ∈ xs, a y = true → b y = false :=
      fun y hy => h y (by simp [hy])
    simp only [List.countP_cons, ih ht]
    cases ha : a x <;> cases hb : b x
    · simp
    · simp; omega
    · simp; omega
    · simp [ha,hb] at h1

theorem count_single_on_unique (s : List Nat) (p : Nat → Bool) (w : Nat)
    (nd : s.Nodup) (mem : w∈s)
    (h : ∀ i∈s, p i = true ↔ i=w) :
    s.countP p=1 := by
  induction s with
  | nil => simp at mem
  | cons x xs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases he : x=w
    · subst x
      have hx : p w=true := (h w (by simp)).mpr rfl
      have hh : xs.countP p = xs.countP (fun _ => false) := by
        apply List.countP_congr
        intro i hi
        have hw : i≠w := by intro eq; subst i; exact hn hi
        simp [h i (by simp [hi]),hw]
      simp [hx,hh]
    · have mem' : w∈xs := by
        rcases List.mem_cons.mp mem with hw|hw
        · exact False.elim (he hw.symm)
        · exact hw
      have hx : p x=false := by
        cases e : p x
        · rfl
        · exact False.elim (he ((h x (by simp)).mp e))
      simp [hx,ih ht mem' (fun i hi => h i (by simp [hi]))]

def recordCount (n : Nat) (e : Seq) : Nat := (List.range n).countP (suffixTest n e)

theorem record_split (n : Nat) (e : Seq) :
    recordCount n e =
      (List.range n).countP (posTest n e) + (List.range n).countP (zeroTest n e) := by
  unfold recordCount
  calc
    _ = (List.range n).countP (fun i => posTest n e i || zeroTest n e i) := by
      apply List.countP_congr
      intro i _
      simp only [Bool.or_eq_true,pos_test_iff,zero_test_iff,suffix_test_iff]
      by_cases z : e i=0
      · have hp : ¬0<e i := by omega
        simpa [hp] using retained_zero_suffix_iff n e i z
      · have hp : 0<e i := by omega
        simp [hp,LastZero,z]
    _ = _ := by
      apply count_disjoint
      intro i _ hp
      have h := (pos_test_iff n e i).mp hp
      cases z : zeroTest n e i
      · rfl
      · have hh := ((zero_test_iff n e i).mp z).1
        omega

theorem zero_count_one (n : Nat) (e : Seq) (w : Nat)
    (hw : w<n) (last : LastZero n e w) :
    (List.range n).countP (zeroTest n e)=1 := by
  apply count_single_on_unique _ _ w List.nodup_range (List.mem_range.mpr hw)
  intro i hm
  rw [zero_test_iff]
  exact ⟨fun h => lastZero_unique n e i w (List.mem_range.mp hm) hw h last,
          fun h => h.symm ▸ last⟩

theorem grow_positive_count (n : Nat) (e : Seq) (pm : Nat → Bool) (w : Nat)
    (hw : w<n) (last : LastZero n e w) :
    (List.range (n+1)).countP (posTest (n+1) (grow e pm)) =
      (List.range n).countP (posTest n e) + (pm w).toNat := by
  rw [List.range_succ_eq_map,List.countP_cons,List.countP_map]
  have hzero : posTest (n+1) (grow e pm) 0 = false := rfl
  simp [hzero]
  let old := posTest n e
  let extra := fun i => (i==w) && pm w
  have split : (List.range n).countP (posTest (n+1) (grow e pm) ∘ Nat.succ) =
      (List.range n).countP (fun i => old i || extra i) := by
    apply List.countP_congr
    intro i hi
    simp only [Function.comp_apply,Bool.or_eq_true,old,pos_test_iff,extra,
      Bool.and_eq_true,beq_iff_eq]
    rw [new_positive_suffix]
    have iff1 : LastZero n e i ↔ i=w :=
      ⟨fun h => lastZero_unique n e i w (List.mem_range.mp hi) hw h last,
        fun h => h.symm ▸ last⟩
    rw [iff1]
    constructor
    · rintro (h | ⟨hp,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl,hp⟩
    · rintro (h | ⟨rfl,hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hp,rfl⟩
  rw [split, count_disjoint old extra]
  · congr 1
    cases hpm : pm w
    · simp [extra,hpm]
    · apply count_single_on_unique _ _ w List.nodup_range (List.mem_range.mpr hw)
      intro i _
      simp [extra,hpm]
  · intro i _ hp
    have hpos := ((pos_test_iff n e i).mp hp).1
    have hv : i≠w := by intro h; subst i; have hz := last.1; omega
    simp [extra,hv]

theorem record_count_grow (n : Nat) (e : Seq) (pm : Nat → Bool) (w : Nat)
    (hw : w<n) (last : LastZero n e w) :
    recordCount (n+1) (grow e pm) = recordCount n e + (pm w).toNat := by
  obtain ⟨v,hv,lv⟩ := lastZero_exists (n+1) (grow e pm) ⟨0,by omega,rfl⟩
  rw [record_split (n+1), record_split n, grow_positive_count n e pm w hw last,
    zero_count_one n e w hw last, zero_count_one (n+1) (grow e pm) v hv lv]
  omega

end PoweredCatalan.InversionGrowth
