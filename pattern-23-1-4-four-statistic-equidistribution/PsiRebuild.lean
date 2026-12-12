import PsiReverseFoundations

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.Crossing

theorem upper_rebuild_raw (R w : List Nat)
    (order : ordered R=(ordered w).map Nat.succ) (x : Nat) (hx : x∈w) :
    liftUpper R (rankOf w x)=x := by
  let q := ordered w
  let i := q.idxOf x
  have hi : i<q.length := List.idxOf_lt_length_iff.mpr ((ordered_mem x w).mpr hx)
  have hg : q[i]=x := List.getElem_idxOf hi
  unfold liftUpper valueAt rankOf
  change ((ordered R)[i+1-1]?.getD 0)-1=x
  rw [Nat.add_sub_cancel,order]
  change ((q.map Nat.succ)[i]?.getD 0)-1=x
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,hg]
  rfl

theorem upper_rebuild (R : List Nat) (A : Forest)
    (order : ordered R=(ordered A.labels).map Nat.succ) :
    upperForest R (A.relabel (rankOf A.labels))=A := by
  rw [upperForest,Forest.relabel_relabel]
  refine (Forest.relabel_congr _ id A ?_).trans (Forest.relabel_id A)
  intro x hx
  exact upper_rebuild_raw R A.labels order x hx

theorem lower_rebuild_raw (L w B : List Nat) (n x : Nat)
    (old : ordered w=B++[n]) (order : ordered L=B.map Nat.succ) (hx : x∈w) :
    liftLeft L n ((ordered w).idxOf x)=x := by
  let i := (ordered w).idxOf x
  have hi : i<(ordered w).length := List.idxOf_lt_length_iff.mpr ((ordered_mem x w).mpr hx)
  have hget : (ordered w)[i]?=some x := by
    rw [List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
  have len : L.length=B.length := by
    have h := congrArg List.length order
    simpa using h
  have ib : i≤B.length := by rw [old] at hi; simp at hi; omega
  change liftLeft L n i=x
  by_cases eq : i=B.length
  · have eq' : i=L.length := by omega
    rw [liftLeft,ite_eq_left eq']
    rw [old,List.getElem?_append_right (by omega : B.length≤i)] at hget
    simpa [eq,eq'] using hget
  · have less : i<B.length := by omega
    have ine : i≠L.length := by omega
    rw [old,List.getElem?_append_left less] at hget
    unfold liftLeft
    rw [ite_eq_right ine,valueAt,order,List.getElem?_map,hget]
    rfl

theorem lastTree_rebuild (L B : List Nat) (n x : Nat) (C : Forest)
    (old : ordered (x::C.labels)=B++[n])
    (order : ordered L=B.map Nat.succ)
    (nd : (x::C.labels).Nodup) (inc : (Tree.node x C).increases) :
    lastTree L n (C.relabel (fun y=>(ordered (x::C.labels)).idxOf y)) = .node x C := by
  have root := root_rank_is_one x C inc nd
  change (ordered (x::C.labels)).idxOf x+1=1 at root
  have r0 : (ordered (x::C.labels)).idxOf x=0 := by omega
  have e := lower_rebuild_raw L (x::C.labels) B n x old order (by simp)
  rw [r0] at e
  unfold lastTree
  rw [e,Forest.relabel_relabel]
  congr 1
  refine (Forest.relabel_congr _ id C ?_).trans (Forest.relabel_id C)
  intro y hy
  exact lower_rebuild_raw L (x::C.labels) B n y old order (by simp [hy])

mutual
  theorem Tree.label_le_leaf (t : Tree) (h : t.increases) (x : Nat) (hx : x∈t.labels) :
      ∃ y∈t.leaves, x≤y := by
    cases t with
    | node t C =>
      rcases List.mem_cons.mp hx with eq|hr
      · subst x
        cases C with
        | nil => exact ⟨t,by simp [Tree.leaves],by omega⟩
        | cons a w =>
          obtain ⟨y,hy⟩ := Tree.leaf_exists a
          have hy' : y∈(Forest.cons a w).labels := by simp [Forest.labels,Tree.leaf_mem_labels _ _ hy]
          exact ⟨y,by simp [Tree.leaves,hy],Nat.le_of_lt (h.1 y hy')⟩
      · obtain ⟨y,hy,he⟩ := Forest.label_le_leaf C h.2 x hr
        cases C with
        | nil => simp [Forest.leaves] at hy
        | cons a w => exact ⟨y,hy,he⟩
  theorem Forest.label_le_leaf (f : Forest) (h : f.increases) (x : Nat) (hx : x∈f.labels) :
      ∃ y∈f.leaves, x≤y := by
    cases f with
    | nil => simp [Forest.labels] at hx
    | cons a t =>
      rcases List.mem_append.mp hx with ha|ht
      · obtain ⟨y,hy,he⟩ := Tree.label_le_leaf a h.1 x ha
        exact ⟨y,by simp [Forest.leaves,hy],he⟩
      · obtain ⟨y,hy,he⟩ := Forest.label_le_leaf t h.2 x ht
        exact ⟨y,by simp [Forest.leaves,hy],he⟩
end

theorem standard_liftRanks (r p : List Nat) (h : PermWord p) (len : p.length=r.length)
    (sr : List.Pairwise (·≤·) r) (nd : r.Nodup) :
    standard (liftRanks r p)=p := by
  have order := ordered_liftRanks r p h len sr
  rw [standard_ranks]
  unfold liftRanks
  rw [List.map_map]
  have he : p.map ((rankOf (liftRanks r p)) ∘ (fun i=>r[i-1]?.getD 0))=p.map id := by
    apply List.map_congr_left
    intro x hx
    have br := permWord_bounds h x hx
    rw [len] at br
    have hh : x-1<r.length := by omega
    have e2 := List.getElem?_eq_getElem hh
    have hAt := idxOf_get nd _ hh
    change (ordered (liftRanks r p)).idxOf (r[x-1]?.getD 0)+1=x
    rw [order,e2,Option.getD_some,hAt]
    omega
  change p.map (rankOf (liftRanks r p) ∘ (fun x=>r[x-1]?.getD 0))=p
  rw [he,List.map_id]

structure DecodeStep (n : Nat) (f : Forest) (L : List Nat) (V : Forest)
    (R : List Nat) (U : Forest) : Prop where
  read : sourceUnattach f (n+1)=some (L,V,R,U)
  low : IsCallan L.length V
  up : IsCallan R.length U
  size : L.length+R.length=n
  sortedL : List.Pairwise (·≤·) L
  sortedR : List.Pairwise (·≤·) R
  norm : PermWord (L++1::R)
  rebuild : ∀ l r, l.Perm L → r.Perm R →
    sourceAttach l (n+1) (upperForest r U) V=f

theorem decode_step (n : Nat) (f : Forest) (h : IsCallan (n+1) f) :
    ∃ L V R U, DecodeStep n f L V R U := by
  have nef : f≠.nil := by
    intro e; subst f
    have h0 := h.1.length_eq; simp [Forest.labels] at h0
  obtain ⟨A,T,hp⟩ := popLast_exists f nef
  cases T with
  | node x C =>
    have hf := popLast_sound f A (.node x C) hp
    have hc : IsCallan (n+1) (A.app (.cons (.node x C) .nil)) := hf ▸ h
    obtain ⟨B,parts,bs,hfil⟩ := source_last_ordered_parts n A x C hc
    obtain ⟨L,V,R,U,read,validV,validU,size⟩ := sourceUnattach_valid_parts n f h
    have keys : sourceUnattach f (n+1)=some
        (B.map Nat.succ,C.relabel (fun y=>(ordered (x::C.labels)).idxOf y),
          (ordered A.labels).map Nat.succ,A.relabel (rankOf A.labels)) := by
      simp only [sourceUnattach,hp,hfil]
      rfl
    have e := Option.some.inj (read.symm.trans keys)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    have inc := (Forest.increases_app_iff _ _).mp hc.2.1
    have labelF : (A.labels++(x::C.labels)).Perm ((List.range (n+1)).map Nat.succ) := by
      simpa [Forest.labels,Tree.labels] using hc.1
    have nd : (x::C.labels).Nodup := by
      have n1 : PermWord (A.labels++(x::C.labels)) := by
        unfold PermWord
        have len := labelF.length_eq
        simp only [List.length_map,List.length_range] at len
        rw [len]
        exact labelF
      exact (List.nodup_append.mp (permWord_nodup n1)).2.1
    have bs0 : List.Pairwise (·≤·) B := by
      have g := ordered_sorted (x::C.labels)
      rw [parts] at g
      exact (List.pairwise_append.mp g).1
    have soL : List.Pairwise (·≤·) (B.map Nat.succ) :=
      List.pairwise_map.mpr (bs0.imp (fun q=>by omega))
    have soR : List.Pairwise (·≤·) ((ordered A.labels).map Nat.succ) :=
      List.pairwise_map.mpr ((ordered_sorted A.labels).imp (fun q=>by omega))
    have pNew : ((ordered A.labels)++B++[n+1]).Perm ((List.range (n+1)).map Nat.succ) := by
      rw [List.append_assoc,←parts]
      exact ((ordered_perm _).append (ordered_perm _)).trans labelF
    refine ⟨_,_,_,_,read,validV,validU,size,soL,soR,reconstruct_from_tree_labels _ _ n pNew,?_⟩
    intro l r pl pr
    have lsort : ordered l=B.map Nat.succ :=
      sorted_perm_unique _ _ (ordered_sorted l) soL ((ordered_perm _).trans pl)
    have rsort : ordered r=(ordered A.labels).map Nat.succ :=
      sorted_perm_unique _ _ (ordered_sorted r) soR ((ordered_perm _).trans pr)
    have lv := pl.length_eq
    simp only [List.length_map] at lv
    have vValid : IsCallan l.length
        (C.relabel (fun y=>(ordered (x::C.labels)).idxOf y)) := by
      rw [lv]; simpa using validV
    rw [sourceAttach_eq _ _ _ _ vValid,upper_rebuild r A rsort,
      lastTree_rebuild l B (n+1) x C parts lsort nd inc.2.1,hf]

theorem sourceAttach_cross_reverse (L R : List Nat) (n : Nat) (U V : Forest)
    (p : PermWord (L++1::R))
    (uValid : IsCallan R.length U) (vValid : IsCallan L.length V)
    (vLeaf : L≠[] → V.leaves.Perm (((ascentTops (standard L)).map (fun x=>x-1))++[L.length]))
    (valid : IsCallan n (sourceAttach L n (upperForest R U) V)) :
    CrossBound L R := by
  rw [sourceAttach_eq _ _ _ _ vValid] at valid
  intro a ha r hr
  have rb := (split_bounds L R p r (List.mem_append.mpr (Or.inr hr))).1
  have ab := (split_bounds L R p a (List.mem_append.mpr (Or.inl (ascentTops_mem L a ha)))).1
  have inc := (Forest.increases_app_iff _ _).mp valid.2.1
  have rLabel : r-1 ∈ (upperForest R U).labels :=
    (upper_labels R U uValid).mem_iff.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
  obtain ⟨u,hu,le⟩ := Forest.label_le_leaf (upperForest R U) inc.1 (r-1) rLabel
  have aLeaf : a-1 ∈ (lastTree L n V).leaves :=
    (lastTree_leaves_formula L n V vValid vLeaf).mem_iff.mpr
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  have ord := valid.2.2
  simp only [Forest.leaves_app,Forest.leaves,List.append_nil] at ord
  have lr := (List.pairwise_append.mp ord).2.2 u hu (a-1) aLeaf
  omega

end PoweredCatalan.CallanGrowth
