import PsiInverse

namespace PoweredCatalan.CallanGrowth

theorem normalized_upper_valid (U : Forest)
    (nd : U.labels.Nodup) (inc : U.increases)
    (leaf : List.Pairwise (·<·) U.leaves) :
    IsCallan U.labels.length (U.relabel (rankOf U.labels)) := by
  refine ⟨?_,?_,?_⟩
  · rw [Forest.labels_relabel,←standard_ranks]
    exact standard_normalized _ nd
  · exact Forest.increases_relabel _ _ inc
      (fun x hx y hy hxy => (rank_lt U.labels x y hx hy).mpr hxy)
  · rw [Forest.leaves_relabel,List.pairwise_map]
    rw [List.pairwise_iff_getElem] at leaf ⊢
    intro i j hi hj hlt
    have hl := leaf i j hi hj hlt
    have hI := Forest.leaf_mem_labels U _ (List.getElem_mem hi)
    have hJ := Forest.leaf_mem_labels U _ (List.getElem_mem hj)
    exact (rank_lt U.labels _ _ hI hJ).mpr hl

theorem root_rank_is_one (x : Nat) (C : Forest) (inc : (Tree.node x C).increases)
    (nd : (x::C.labels).Nodup) :
    rankOf (x::C.labels) x=1 := by
  let w := x::C.labels
  let a := w |> ordered
  have len : 0<a.length := by simp [a,w]
  have sorted := ordered_sorted w
  have h0 : a[0] ∈ w := (ordered_mem _ w).mp (List.getElem_mem len)
  have hh : a[0]=x := by
    rcases List.mem_cons.mp h0 with he|hc
    · exact he
    · have pos := inc.1 _ hc
      have xx : x∈a := (ordered_mem _ w).mpr (by simp [w])
      obtain ⟨j,hj,he⟩ := List.getElem_of_mem xx
      by_cases z : j=0
      · subst j; omega
      · have he' := (List.pairwise_iff_getElem.mp sorted) 0 j len hj (by omega)
        change a[0]≤a[j] at he'
        rw [he] at he'
        omega
  have nda : a.Nodup := (ordered_perm w).nodup_iff.mpr nd
  have nd' := idxOf_get nda 0 len
  rw [hh] at nd'
  unfold rankOf
  change a.idxOf x+1=1
  omega

theorem normalized_lower_valid (x : Nat) (C : Forest)
    (nd : (x::C.labels).Nodup) (inc : (Tree.node x C).increases)
    (leaf : List.Pairwise (·<·) C.leaves) :
    IsCallan C.labels.length
      (C.relabel (fun y => (ordered (x::C.labels)).idxOf y)) := by
  let w := x::C.labels
  let g := fun y => (ordered w).idxOf y
  have two (a b : Nat) (ha : a∈C.labels) (hb : b∈C.labels) :
      g a<g b ↔ a<b := by
    have he := rank_lt w a b (by simp [w,ha]) (by simp [w,hb])
    unfold rankOf at he
    dsimp [g]
    omega
  refine ⟨?_,Forest.increases_relabel _ _ inc.2
    (fun a ha b hb hlt => (two a b ha hb).mpr hlt),?_⟩
  · rw [Forest.labels_relabel]
    have pp := standard_normalized w nd
    rw [standard_ranks] at pp
    have hp := pp.map (fun x => x-1)
    rw [List.map_map,List.map_map] at hp
    have eq1 : (fun x=>x-1) ∘ Nat.succ = id := by funext x; rfl
    rw [eq1,List.map_id] at hp
    have root1 : g x=0 := by
      have hr := root_rank_is_one x C inc nd
      change g x+1=1 at hr
      omega
    have eqF : ((w.map ((fun x=>x-1) ∘ rankOf w)))=0::C.labels.map g := by
      change w.map g = 0::C.labels.map g
      simp [w,root1]
    rw [eqF] at hp
    have len : w.length=C.labels.length+1 := rfl
    rw [len,List.range_succ_eq_map] at hp
    exact hp.cons_inv
  · rw [Forest.leaves_relabel,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj e
    exact (two _ _ (Forest.leaf_mem_labels _ _ (List.getElem_mem hi))
      (Forest.leaf_mem_labels _ _ (List.getElem_mem hj))).mpr
      ((List.pairwise_iff_getElem.mp leaf) i j hi hj e)

theorem sorted_max_last (w : List Nat) (x : Nat)
    (inw : x∈w) (bound : ∀ y∈w, y≤x) :
    (ordered w).getLast?=some x := by
  let z := ordered w
  have xin : x∈z := (ordered_mem x w).mpr inw
  cases he : z.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp he] at xin
    simp at xin
  | some y =>
    have hy := bound y ((ordered_mem y w).mp (List.mem_of_getLast? he))
    obtain ⟨v,hv⟩ := List.getLast?_eq_some_iff.mp he
    have ordered0 := ordered_sorted w
    change List.Pairwise (·≤·) z at ordered0
    rw [hv] at ordered0 xin
    rcases List.mem_append.mp xin with xIn|eqY
    · have h := (List.pairwise_append.mp ordered0).2.2 x xIn y (by simp)
      have eq0 : x=y := by omega
      exact congrArg some eq0.symm
    · simp at eqY
      exact congrArg some eqY.symm

theorem source_last_part_max (n : Nat) (U : Forest) (x : Nat) (C : Forest)
    (h : IsCallan (n+1) (U.app (.cons (.node x C) .nil))) :
    n+1 ∈ (Tree.node x C).labels := by
  have hm := callan_largest_is_leaf h (by omega)
  simp only [Forest.leaves_app,Forest.leaves,List.append_nil] at hm
  rcases List.mem_append.mp hm with he|he
  · obtain ⟨y,hy⟩ := Tree.leaf_exists (.node x C)
    have yb : y≤n+1 := by
      have hy' : y∈(U.app (.cons (.node x C) .nil)).labels := by
        simp [Forest.labels,Tree.leaf_mem_labels _ _ hy]
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hy')
      have hh := List.mem_range.mp hz
      omega
    have ps := h.2.2
    simp only [Forest.leaves_app,Forest.leaves,List.append_nil] at ps
    have b := (List.pairwise_append.mp ps).2.2 _ he _ hy
    omega
  · exact Tree.leaf_mem_labels _ _ he

theorem source_last_ordered_parts (n : Nat) (U : Forest) (x : Nat) (C : Forest)
    (h : IsCallan (n+1) (U.app (.cons (.node x C) .nil))) :
    ∃ L, ordered (x::C.labels)=L++[n+1] ∧
      L.length=C.labels.length ∧
      (ordered (x::C.labels)).filter (·!=n+1)=L := by
  let w := x::C.labels
  have max : n+1∈w := source_last_part_max n U x C h
  have bound : ∀ y∈w,y≤n+1 := by
    intro y hy
    have hy' : y∈(U.app (.cons (.node x C) .nil)).labels := by
      simp only [Forest.labels_app,Forest.labels,Tree.labels,List.append_nil]
      exact List.mem_append.mpr (Or.inr hy)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hy')
    have hr := List.mem_range.mp hj
    omega
  obtain ⟨L,he⟩ := List.getLast?_eq_some_iff.mp (sorted_max_last w (n+1) max bound)
  have ml : (ordered w).length=w.length := ordered_length _
  have len : L.length=C.labels.length := by rw [he] at ml; simp [w] at ml; omega
  have ndOld : (U.labels ++ w).Nodup := by
    have norm : PermWord ((U.app (.cons (.node x C) .nil)).labels) := by
      have hk := h.1.length_eq
      simp only [List.length_map,List.length_range] at hk
      unfold PermWord
      rw [hk]
      exact h.1
    simpa [Forest.labels,Tree.labels,w] using permWord_nodup norm
  have nd : (ordered w).Nodup := (ordered_perm w).nodup_iff.mpr (List.nodup_append.mp ndOld).2.1
  rw [he] at nd
  have out : ∀ y∈L, y≠n+1 :=
    fun y hy => (List.nodup_append.mp nd).2.2 y hy (n+1) (by simp)
  have hf : L.filter (·!=n+1)=L := by
    apply List.filter_eq_self.mpr
    intro y hy
    have nv := out y hy
    simp [nv]
  refine ⟨L,he,len,?_⟩
  change ((ordered w).filter (·!=n+1))=L
  rw [he,List.filter_append,hf]
  simp

theorem sourceUnattach_valid_parts (n : Nat) (f : Forest) (h : IsCallan (n+1) f) :
    ∃ L V R U, sourceUnattach f (n+1)=some (L,V,R,U) ∧
      IsCallan L.length V ∧ IsCallan R.length U ∧ L.length+R.length=n := by
  have ne : f≠.nil := by
    intro hf
    subst f
    have eq := h.1.length_eq
    simp [Forest.labels] at eq
  obtain ⟨A,T,hp⟩ := popLast_exists f ne
  cases T with
  | node x C =>
    have hf := popLast_sound f A (.node x C) hp
    have hc : IsCallan (n+1) (A.app (.cons (.node x C) .nil)) := hf ▸ h
    obtain ⟨L,hL,hlen,hfil⟩ := source_last_ordered_parts n A x C hc
    let V := C.relabel (fun y => (ordered (x::C.labels)).idxOf y)
    let U := A.relabel (rankOf A.labels)
    let R := ordered A.labels
    have nd : (A.labels++(x::C.labels)).Nodup := by
      have hn : PermWord f.labels := by
        have qe := h.1.length_eq
        simp only [List.length_map,List.length_range] at qe
        unfold PermWord
        rw [qe]
        exact h.1
      have hp := permWord_nodup hn
      rw [hf] at hp
      simpa [Forest.labels,Tree.labels] using hp
    have iA := (Forest.increases_app_iff _ _).mp hc.2.1
    have pp := hc.2.2
    simp only [Forest.leaves_app,Forest.leaves,List.append_nil] at pp
    have pa := (List.pairwise_append.mp pp).1
    have pc : List.Pairwise (·<·) C.leaves := by
      have pt := (List.pairwise_append.mp pp).2.1
      cases C with
      | nil => simp [Forest.leaves]
      | cons a t => exact pt
    have nA : A.labels.Nodup := (List.nodup_append.mp nd).1
    have nC : (x::C.labels).Nodup := (List.nodup_append.mp nd).2.1
    have v1 := normalized_lower_valid x C nC iA.2.1 pc
    have u1 := normalized_upper_valid A nA iA.1 pa
    have eq : sourceUnattach f (n+1)=some (L.map Nat.succ,V,R.map Nat.succ,U) := by
      simp only [sourceUnattach,hp,hfil]
      rfl
    refine ⟨L.map Nat.succ,V,R.map Nat.succ,U,eq,?_,?_,?_⟩
    · simpa only [List.length_map,hlen] using v1
    · simpa only [List.length_map,R,ordered_length] using u1
    · rw [List.length_map,List.length_map,hlen]
      have q := hc.1.length_eq
      simp [Forest.labels,Tree.labels] at q
      dsimp [R]
      rw [ordered_length]
      omega

/-- Given the two disjoint absolute label parts and the removed largest
leaf, reconstruction with the separating minimum is a genuine permutation. -/
theorem reconstruct_from_tree_labels (A B : List Nat) (n : Nat)
    (h : (A++B++[n+1]).Perm ((List.range (n+1)).map Nat.succ)) :
    PermWord ((B.map Nat.succ)++1::(A.map Nat.succ)) := by
  have len : A.length+B.length=n := by
    have hh := h.length_eq
    simp at hh
    omega
  have mv1 := List.perm_append_comm (l₁ := [n+1]) (l₂ := A++B)
  have mv2 := List.perm_append_comm (l₁ := (List.range n).map Nat.succ) (l₂ := [n+1])
  rw [List.range_succ,List.map_append] at h
  have mid : ((n+1)::(A++B)).Perm ((n+1)::(List.range n).map Nat.succ) := by
    exact mv1.trans (h.trans mv2)
  have hp := mid.cons_inv.map Nat.succ
  rw [List.map_append] at hp
  have rear := List.perm_append_comm (l₁ := (B.map Nat.succ)) (l₂ := [1])
  have twice := List.perm_append_comm (l₁ := A.map Nat.succ) (l₂ := B.map Nat.succ)
  have grow := ((rear.append_right (A.map Nat.succ)).trans ((twice.symm.trans hp).cons 1))
  unfold PermWord
  have l : ((B.map Nat.succ)++1::(A.map Nat.succ)).length=n+1 := by simp; omega
  rw [l,List.range_succ_eq_map,List.map_cons]
  simpa [List.append_assoc] using grow

theorem liftRanks_perm (r p : List Nat) (h : PermWord p) (len : p.length=r.length) :
    (liftRanks r p).Perm r := by
  let lookup := fun x : Nat => r[x-1]?.getD 0
  have hp := h.map lookup
  rw [len] at hp
  have eq : (((List.range r.length).map Nat.succ).map lookup)=r := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    simp [lookup,List.getElem?_eq_getElem hj]
  rw [eq] at hp
  exact hp

theorem ordered_liftRanks (r p : List Nat) (h : PermWord p) (len : p.length=r.length)
    (s : List.Pairwise (·≤·) r) : ordered (liftRanks r p)=r :=
  sorted_perm_unique _ _ (ordered_sorted _) s
    ((ordered_perm _).trans (liftRanks_perm r p h len))

end PoweredCatalan.CallanGrowth
