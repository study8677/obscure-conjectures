import InversionRecordCount

namespace PoweredCatalan.InversionGrowth

theorem zeroAt_map_range (n : Nat) (e : Seq) :
    (List.range (zeros n e).length).map (zeroAt n e) = zeros n e := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [zeroAt,List.getElem?_eq_getElem hi]

theorem zeros_grow (n : Nat) (e : Seq) (pm : Nat → Bool) :
    zeros (n+1) (grow e pm) = 0 :: (((zeros n e).filter fun i => !(pm i)).map Nat.succ) := by
  unfold zeros
  rw [List.range_succ_eq_map]
  simp only [List.filter_cons,List.filter_map,List.filter_filter]
  have hz : (grow e pm 0 == 0) = true := rfl
  rw [hz]
  simp only [ite_true,List.cons.injEq,true_and]
  congr 1
  apply List.filter_congr
  intro x _
  unfold Function.comp
  by_cases z : e x=0
  · cases h : pm x <;> simp [grow,growTail,z,h]
  · simp [grow,growTail,z]

theorem count_rank_ge (k b : Nat) :
    (List.range k).countP (fun x => decide (b≤x)) = k-b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.countP_append]
    simp [ih]
    split <;> omega

theorem count_mask_normal (k : Nat) (pm : Nat → Bool) (a b : Nat)
    (hab : a<b) (hb : b≤k)
    (spec : ∀ i<k, pm i=true ↔ i=a ∨ b≤i) :
    (List.range k).countP pm = 1+(k-b) := by
  have counts : (List.range k).countP pm =
      (List.range k).countP (fun i => (i==a) || decide (b≤i)) := by
    apply List.countP_congr
    intro i hi
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact spec i (List.mem_range.mp hi)
  rw [counts, count_disjoint]
  · rw [count_rank_ge]
    have h := count_single_on_unique (List.range k) (fun i => i==a) a
      List.nodup_range (List.mem_range.mpr (by omega)) (by simp)
    rw [h]
  · intro x _ h
    have hh : x=a := by simpa using h
    simp [hh,show ¬b≤a from by omega]

theorem countP_partition {A : Type} (p : A → Bool) (xs : List A) :
    xs.countP p + xs.countP (fun x => !(p x)) = xs.length := by
  have hh : ∀ x∈xs, p x = true → (!(p x)) = false := by
    intro x _ b
    simp [b]
  rw [← count_disjoint p (fun x => !(p x)) xs hh]
  simp

theorem zeros_count_grow (n : Nat) (e : Seq) (pm : Nat → Bool) :
    (zeros (n+1) (grow e pm)).length =
      (zeros n e).length + 1 - (zeros n e).countP pm := by
  rw [zeros_grow]
  simp only [List.length_cons,List.length_map,← List.countP_eq_length_filter]
  have h := countP_partition pm (zeros n e)
  omega

theorem zero_rank_of_zeroAt (n : Nat) (e : Seq) (j : Nat)
    (hj : j<(zeros n e).length) :
    (zeros n e).idxOf (zeroAt n e j) = j := by
  let a := (zeros n e).idxOf (zeroAt n e j)
  have ha : a<(zeros n e).length := List.idxOf_lt_length_iff.mpr (zeroAt_in n e j hj)
  have a_to_j : zeroAt n e a = zeroAt n e j := by
    simp only [zeroAt,List.getElem?_eq_getElem ha,Option.getD_some]
    exact List.getElem_idxOf ha
  by_cases h₁ : a<j
  · have hh := (zeroAt_lt n e a j ha hj).mpr h₁; omega
  · by_cases h₂ : j<a
    · have hh := (zeroAt_lt n e j a hj ha).mpr h₂; omega
    · show a=j; omega

def markFor (n : Nat) (e : Seq) (a b : Nat) (i : Nat) : Bool :=
  (e i == 0) && ((zeros n e).idxOf i == a || decide (b ≤ (zeros n e).idxOf i))

theorem markFor_ordered (n : Nat) (e : Seq) (a b i : Nat)
    (hi : i<(zeros n e).length) :
    orderedMask n e (markFor n e a b) i ↔ i=a ∨ b≤i := by
  have h0 := ((mem_zeros n e _).mp (zeroAt_in n e i hi)).2
  simp [orderedMask,markFor,zero_rank_of_zeroAt n e i hi,h0]

theorem markFor_legal (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) : Legal n e (markFor n e a b) :=
  (promotion_normal_form n e _).mpr
    (Or.inr ⟨a,b,hab,hb,fun i hi => markFor_ordered n e a b i hi⟩)

theorem markFor_count (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    (zeros n e).countP (markFor n e a b) = 1+((zeros n e).length-b) := by
  have hh := @List.countP_map Nat Nat (markFor n e a b) (zeroAt n e) (List.range (zeros n e).length)
  rw [zeroAt_map_range] at hh
  exact hh.trans (count_mask_normal _ _ a b hab hb (fun i hi => markFor_ordered n e a b i hi))

theorem zeros_count_markFor (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    (zeros (n+1) (grow e (markFor n e a b))).length = b := by
  rw [zeros_count_grow,markFor_count n e a b hab hb]
  omega

theorem markFor_last_zero (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    markFor n e a b (zeroAt n e ((zeros n e).length-1)) = true ↔
      b<(zeros n e).length ∨ a+1=(zeros n e).length := by
  have hn : (zeros n e).length-1<(zeros n e).length := by omega
  rw [← orderedMask,markFor_ordered n e a b _ hn]
  omega

/-- Actual counted inversion-sequence statistic for the selected interval.
b is the new root degree (zero count), a is the additional old-zero index. -/
theorem record_count_markFor (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    recordCount (n+1) (grow e (markFor n e a b)) =
      recordCount n e +
      (if b<(zeros n e).length ∨ a+1=(zeros n e).length then 1 else 0) := by
  let w := zeroAt n e ((zeros n e).length-1)
  have pos : (zeros n e).length>0 := by omega
  have hw : w<n := ((mem_zeros n e _).mp (zeroAt_in n e _ (by omega))).1
  rw [record_count_grow n e _ w hw (last_zero_at n e pos)]
  have hh := markFor_last_zero n e a b hab hb
  change (markFor n e a b w = true ↔ _) at hh
  cases b0 : markFor n e a b w <;> simp_all

end PoweredCatalan.InversionGrowth
