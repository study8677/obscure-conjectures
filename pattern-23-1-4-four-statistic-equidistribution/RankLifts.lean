import RankCode

namespace PoweredCatalan.CallanGrowth

def valueAt (w : List Nat) (i : Nat) : Nat := (ordered w)[i]?.getD 0

def liftUpper (w : List Nat) (j : Nat) : Nat := valueAt w (j-1)-1
def liftLeft (w : List Nat) (n j : Nat) : Nat := if j=w.length then n else valueAt w j-1

@[simp] theorem ordered_length (w : List Nat) : (ordered w).length=w.length :=
  (ordered_perm w).length_eq

theorem valueAt_eq_get (w : List Nat) (i : Nat) (hi : i<w.length) :
    valueAt w i=(ordered w)[i]'(by simpa using hi) := by
  simp [valueAt,List.getElem?_eq_getElem (show i<(ordered w).length by simpa using hi)]

theorem valueAt_mem (w : List Nat) (i : Nat) (hi : i<w.length) : valueAt w i∈w := by
  rw [valueAt_eq_get w i hi,←ordered_mem]
  exact List.getElem_mem _

theorem valueAt_rank (w : List Nat) (x : Nat) (h : x∈w) :
    valueAt w (rankOf w x-1)=x := by
  have hm : x∈ordered w := (ordered_mem x w).mpr h
  have hi := List.idxOf_lt_length_iff.mpr hm
  unfold rankOf
  simp only [Nat.add_sub_cancel]
  rw [valueAt_eq_get w _ (by simpa using hi)]
  exact List.getElem_idxOf hi

theorem rankOf_range (w : List Nat) (x : Nat) (h : x∈w) :
    0<rankOf w x ∧ rankOf w x≤w.length := by
  have hm := (List.idxOf_lt_length_iff.mpr ((ordered_mem x w).mpr h))
  have hh : (ordered w).idxOf x < w.length := by simpa using hm
  unfold rankOf
  omega

theorem valueAt_strict (w : List Nat) (h : w.Nodup) (i j : Nat)
    (hi : i<w.length) (hj : j<w.length) : valueAt w i < valueAt w j ↔ i<j := by
  have h1 := valueAt_mem w i hi
  have h2 := valueAt_mem w j hj
  have e1 : rankOf w (valueAt w i)=i+1 := by
    rw [valueAt_eq_get w i hi,rank_eq_position w h i]
  have e2 : rankOf w (valueAt w j)=j+1 := by
    rw [valueAt_eq_get w j hj,rank_eq_position w h j]
  have r := rank_lt w _ _ h1 h2
  rw [e1,e2] at r
  omega

theorem map_value_range (w : List Nat) :
    ((List.range w.length).map (valueAt w)) = ordered w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map,List.getElem_range,valueAt_eq_get w i (by simpa using h2)]

theorem map_upper_range (w : List Nat) :
    (((List.range w.length).map Nat.succ).map (liftUpper w)).Perm (w.map (fun x=>x-1)) := by
  have h := congrArg (fun z : List Nat => z.map (fun x => x-1)) (map_value_range w)
  simp only [List.map_map] at h ⊢
  have eq : liftUpper w ∘ Nat.succ = (fun x=>x-1) ∘ valueAt w := by
    funext i; simp [liftUpper]
  rw [eq,h]
  exact (ordered_perm w).map _

theorem map_lower_range (w : List Nat) (n : Nat) :
    (((List.range w.length).map (liftLeft w n))).Perm (w.map (fun x=>x-1)) := by
  have he : ((List.range w.length).map (liftLeft w n)) =
      ((List.range w.length).map (fun i=>valueAt w i-1)) := by
    apply List.map_congr_left
    intro x hx
    have hi := List.mem_range.mp hx
    simp [liftLeft,show x≠w.length by omega]
  have h := congrArg (fun z : List Nat => z.map (fun x=>x-1)) (map_value_range w)
  simp only [List.map_map] at h
  change ((List.range w.length).map (fun i=>valueAt w i-1)) = _ at h
  rw [he,h]
  exact (ordered_perm w).map _

theorem liftUpper_order (w : List Nat) (nd : w.Nodup)
    (pos : ∀ x∈w,1<x) (a b : Nat) (hA : 0<a ∧ a≤w.length) (hB : 0<b ∧ b≤w.length) :
    liftUpper w a<liftUpper w b ↔ a<b := by
  have ha : a-1<w.length := by omega
  have hb : b-1<w.length := by omega
  have ax := pos _ (valueAt_mem w _ ha)
  have bx := pos _ (valueAt_mem w _ hb)
  have hh := valueAt_strict w nd (a-1) (b-1) ha hb
  unfold liftUpper
  omega

theorem liftLeft_order (w : List Nat) (nd : w.Nodup)
    (bound : ∀ x∈w,1<x ∧ x≤n) (a b : Nat)
    (hA : a≤w.length) (hB : b≤w.length) :
    liftLeft w n a < liftLeft w n b ↔ a<b := by
  unfold liftLeft
  by_cases e : a=w.length
  · by_cases e' : b=w.length
    · simp [e,e']
    · have hb : b<w.length := by omega
      have bx := bound _ (valueAt_mem w _ hb)
      simp [e,e']; omega
  · have ha : a<w.length := by omega
    have ax := bound _ (valueAt_mem w _ ha)
    by_cases e' : b=w.length
    · simp [e,e']; omega
    · have hb : b<w.length := by omega
      have bx := bound _ (valueAt_mem w _ hb)
      have h := valueAt_strict w nd a b ha hb
      simp [e,e']; omega

end PoweredCatalan.CallanGrowth
