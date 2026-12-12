import InversionLabels

namespace PoweredCatalan.InversionGrowth

/-- The grow-on-left choices, parameterized by the number of old zeros.
A wrap is recorded by new degree b and extra zero's zero-based rank a. -/
inductive Move (k : Nat) where
  | leaf
  | wrap (a b : Nat) (hab : a<b) (hb : b≤k)

def Move.mask (n : Nat) (e : Seq) :
    Move (zeros n e).length → Nat → Bool
  | .leaf => fun _ => false
  | .wrap a b _ _ => markFor n e a b

def Move.nextDegree {k : Nat} : Move k → Nat
  | .leaf => k+1
  | .wrap _ b _ _ => b

def Move.increment {k : Nat} : Move k → Nat
  | .leaf => 0
  | .wrap a b _ _ => if b<k ∨ a+1=k then 1 else 0

theorem leafLegal (n : Nat) (e : Seq) : Legal n e (fun _ => false) := by
  intro i j k hi hj hk zi zj zk h1 h2
  simp at h1

theorem moveLegal (n : Nat) (e : Seq) (m : Move (zeros n e).length) :
    Legal n e (m.mask n e) := by
  cases m with
  | leaf => exact leafLegal n e
  | wrap a b hab hb => exact markFor_legal n e a b hab hb

theorem moveDegree (n : Nat) (e : Seq) (m : Move (zeros n e).length) :
    (zeros (n+1) (grow e (m.mask n e))).length = m.nextDegree := by
  cases m with
  | leaf => simp [Move.mask,zeros_count_grow,Move.nextDegree]
  | wrap a b hab hb => exact zeros_count_markFor n e a b hab hb

theorem moveRecord (n : Nat) (e : Seq) (m : Move (zeros n e).length) :
    recordCount (n+1) (grow e (m.mask n e)) =
      (if n=0 then 1 else recordCount n e) + m.increment
    ∨ (0<n ∧ ¬∃ i, i<n ∧ e i=0) := by
  by_cases hN : n=0
  · subst n
    left
    cases m with
    | leaf =>
      simp [Move.mask,Move.increment,recordCount,suffixTest]
    | wrap a b hab hb =>
      simp [zeros] at hb
      omega
  · by_cases hz : ∃ i, i<n ∧ e i=0
    · left
      simp only [hN,ite_false]
      cases m with
      | leaf =>
        obtain ⟨w,hw,hl⟩ := lastZero_exists n e hz
        simp [Move.mask,Move.increment,record_count_grow n e _ w hw hl]
      | wrap a b hab hb =>
        exact record_count_markFor n e a b hab hb
    · exact Or.inr ⟨by omega,hz⟩

theorem moveRecord_bounded (n : Nat) (e : Seq) (m : Move (zeros n e).length)
    (hb : Bounded n e) :
    recordCount (n+1) (grow e (m.mask n e)) =
      (if n=0 then 1 else recordCount n e) + m.increment := by
  rcases moveRecord n e m with h|⟨hn,h⟩
  · exact h
  · have h0 := hb 0 hn
    exact False.elim (h ⟨0,hn,by omega⟩)

def SameOn (n : Nat) (e f : Seq) : Prop := ∀ i<n, e i=f i

theorem grows_on_eq (n : Nat) (e : Seq) (u v : Nat → Bool)
    (h : ∀ i<n, e i=0 → u i=v i) :
    SameOn (n+1) (grow e u) (grow e v) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    by_cases z : e i=0
    · have he := h i (by omega) z
      simp [grow,growTail,z,he]
    · simp [grow,growTail,z]

theorem complete_move (n : Nat) (f : Seq) (hb : Bounded (n+1) f)
    (ha : Avoid (n+1) f) :
    ∃ m : Move (zeros n (shrink f)).length,
      SameOn (n+1) (grow (shrink f) (m.mask n (shrink f))) f := by
  obtain ⟨h0,_,_,leg⟩ := (complete_growth_iff n f).mp ⟨hb,ha⟩
  have norm := (promotion_normal_form n (shrink f) (recoverMarks f)).mp leg
  rcases norm with none|⟨a,b,hab,hb,rep⟩
  · refine ⟨.leaf,?_⟩
    rw [← grow_shrink f h0]
    -- Both recovered inputs agree on the original zeros; the outer rewrite
    -- would otherwise expand the already unchanged copy of shrink f.
    simp only [shrink_grow]
    apply grows_on_eq
    intro i hi hz
    obtain ⟨j,hj,he⟩ := zeroAt_surj n (shrink f) i ((mem_zeros n (shrink f) i).mpr ⟨hi,hz⟩)
    have hh := none j hj
    unfold orderedMask at hh
    rw [he] at hh
    cases q : recoverMarks f i <;> simp_all [Move.mask,recoverMarks,shrink]
  · let m : Move (zeros n (shrink f)).length := .wrap a b hab hb
    refine ⟨m,?_⟩
    have goal : SameOn (n+1)
        (grow (shrink f) (m.mask n (shrink f)))
        (grow (shrink f) (recoverMarks f)) := by
      apply grows_on_eq
      intro i hi hz
      obtain ⟨j,hj,he⟩ := zeroAt_surj n (shrink f) i ((mem_zeros n (shrink f) i).mpr ⟨hi,hz⟩)
      have h1 := markFor_ordered n (shrink f) a b j hj
      have h2 := rep j hj
      unfold orderedMask at h1 h2
      rw [he] at h1 h2
      have iff := h1.trans h2.symm
      have eq : markFor n (shrink f) a b i = recoverMarks f i := by
        cases x : markFor n (shrink f) a b i <;> cases y : recoverMarks f i <;> simp_all
      exact eq
    rwa [grow_shrink f h0] at goal

theorem mask_eq_of_same_output (n : Nat) (e : Seq) (u v : Nat → Bool)
    (h : SameOn (n+1) (grow e u) (grow e v)) :
    ∀ i<n, e i=0 → u i=v i := by
  intro i hi z
  have he := h (i+1) (by omega)
  simp [grow,growTail,z] at he
  cases x : u i <;> cases y : v i <;> simp_all

theorem move_unique (n : Nat) (e : Seq) (m m' : Move (zeros n e).length)
    (h : SameOn (n+1) (grow e (m.mask n e)) (grow e (m'.mask n e))) :
    m=m' := by
  have eq := mask_eq_of_same_output n e _ _ h
  have maskEq : ∀ j<(zeros n e).length,
      orderedMask n e (m.mask n e) j ↔ orderedMask n e (m'.mask n e) j := by
    intro j hj
    obtain ⟨hj',z⟩ := (mem_zeros n e _).mp (zeroAt_in n e j hj)
    unfold orderedMask
    rw [eq _ hj' z]
  cases m with
  | leaf =>
    cases m' with
    | leaf => rfl
    | wrap a b hab hb =>
      have hh := (maskEq a (by omega)).mpr
        ((markFor_ordered n e a b a (by omega)).mpr (Or.inl rfl))
      simp [orderedMask,Move.mask] at hh
  | wrap a b hab hb =>
    cases m' with
    | leaf =>
      have hh := (maskEq a (by omega)).mp
        ((markFor_ordered n e a b a (by omega)).mpr (Or.inl rfl))
      simp [orderedMask,Move.mask] at hh
    | wrap a' b' hab' hb' =>
      have spec : ∀ j<(zeros n e).length,
          orderedMask n e (markFor n e a b) j ↔ j=a' ∨ b'≤j :=
        fun j hj => (maskEq j hj).trans (markFor_ordered n e a' b' j hj)
      obtain ⟨he,hb0⟩ := PoweredCatalan.PromotionMask.normal_parameters_unique
        (zeros n e).length (orderedMask n e (markFor n e a b)) a b a' b'
        hab hab' hb hb' (fun j hj => markFor_ordered n e a b j hj) spec
      subst a'; subst b'; rfl

end PoweredCatalan.InversionGrowth
