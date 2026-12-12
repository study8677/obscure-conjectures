import PsiForward

namespace PoweredCatalan.CallanGrowth

theorem sorted_perm_unique (xs ys : List Nat) (hx : List.Pairwise (·≤·) xs)
    (hy : List.Pairwise (·≤·) ys) (he : xs.Perm ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => exact he.symm.eq_nil.symm
  | cons a xs ih =>
    cases ys with
    | nil => have hh := he.length_eq; simp at hh
    | cons b ys =>
      have ha := (List.pairwise_cons.mp hx).1
      have hb := (List.pairwise_cons.mp hy).1
      have am := he.mem_iff.mp (by simp : a∈a::xs)
      have bm := he.mem_iff.mpr (by simp : b∈b::ys)
      have hAB : a≤b := (List.mem_cons.mp bm).elim (fun e=>by omega) (ha b)
      have hBA : b≤a := (List.mem_cons.mp am).elim (fun e=>by omega) (hb a)
      have e : a=b := by omega
      subst b
      exact congrArg (List.cons a) (ih ys (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 he.cons_inv)

theorem sorted_pred (w : List Nat) :
    List.Pairwise (·≤·) ((ordered w).map (fun x=>x-1)) := by
  apply List.pairwise_map.mpr
  exact (ordered_sorted w).imp (fun e => by omega)

theorem sorted_pred_append (w : List Nat) (n : Nat) (hb : ∀ x∈w, x≤n) :
    List.Pairwise (·≤·) (((ordered w).map (fun x=>x-1))++[n]) := by
  refine List.pairwise_append.mpr ⟨sorted_pred w,by simp,?_⟩
  intro a ha b hb'
  simp only [List.mem_singleton] at hb'
  subst b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have he := hb x ((ordered_mem x w).mp hx)
  omega

theorem upper_sorted_labels (R : List Nat) (U : Forest) (h : IsCallan R.length U) :
    ordered (upperForest R U).labels=(ordered R).map (fun x=>x-1) := by
  apply sorted_perm_unique _ _ (ordered_sorted _) (sorted_pred R)
  exact ((ordered_perm _).trans (upper_labels R U h)).trans ((ordered_perm R).symm.map _)

theorem lastTree_sorted_labels (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (hb : ∀ x∈L,x≤n) :
    ordered (lastTree L n V).labels=((ordered L).map (fun x=>x-1))++[n] := by
  apply sorted_perm_unique _ _ (ordered_sorted _) (sorted_pred_append L n hb)
  exact ((ordered_perm _).trans (lastTree_labels L n V h)).trans
    (((ordered_perm L).symm.map _).append (List.Perm.refl [n]))

theorem pred_map_nodup (w : List Nat) (h : w.Nodup) (pos : ∀ x∈w,0<x) :
    (w.map (fun x=>x-1)).Nodup := by
  apply List.pairwise_map.mpr
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have pp : List.Pairwise (·≠·) w := h
  have hp := (List.pairwise_iff_getElem.mp pp) i j hi hj hij
  have pi := pos _ (List.getElem_mem hi)
  have pj := pos _ (List.getElem_mem hj)
  omega

theorem pred_append_nodup (w : List Nat) (n : Nat) (nd : w.Nodup)
    (bound : ∀ x∈w,0<x ∧ x≤n) :
    (((ordered w).map (fun x=>x-1))++[n]).Nodup := by
  have bn : ∀ x∈ordered w,0<x := fun x hx => (bound x ((ordered_mem x w).mp hx)).1
  refine List.nodup_append.mpr ⟨pred_map_nodup _ ((ordered_perm w).nodup_iff.mpr nd) bn,
    by simp,?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have bf := bound x ((ordered_mem x w).mp hx)
  omega

theorem idxOf_get {w : List Nat} (nd : w.Nodup) (i : Nat) (hi : i<w.length) :
    w.idxOf w[i]=i := by
  let j:=w.idxOf w[i]
  have hj : j<w.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have eq : w[j]=w[i] := List.getElem_idxOf hj
  have pn : List.Pairwise (·≠·) w := nd
  have hp := List.pairwise_iff_getElem.mp pn
  have e : i=j := by
    by_cases h1 : i<j
    · exact False.elim (hp i j hi hj h1 eq.symm)
    · by_cases h2 : j<i
      · exact False.elim (hp j i hj hi h2 eq)
      · omega
  exact e.symm

theorem upper_inverse_label (R : List Nat) (x : Nat) (nd : R.Nodup)
    (pos : ∀ j∈R,0<j) (hx : 0<x ∧ x≤R.length) :
    (((ordered R).map (fun y=>y-1)).idxOf (liftUpper R x))+1=x := by
  let w := (ordered R).map (fun y=>y-1)
  have nd' : w.Nodup :=
    pred_map_nodup _ ((ordered_perm R).nodup_iff.mpr nd)
      (fun y hy => pos y ((ordered_mem y R).mp hy))
  have hi : x-1<w.length := by simp [w]; omega
  have hv : x-1<R.length := by omega
  have vv : w[x-1]=liftUpper R x := by
    simp only [w,List.getElem_map,liftUpper,valueAt_eq_get R (x-1) hv]
  have he := idxOf_get nd' (x-1) hi
  rw [vv] at he
  change w.idxOf (liftUpper R x)+1=x
  omega

theorem lower_inverse_label (L : List Nat) (n x : Nat) (nd : L.Nodup)
    (bound : ∀ y∈L,0<y ∧ y≤n) (hx : x≤L.length) :
    (((ordered L).map (fun y=>y-1))++[n]).idxOf (liftLeft L n x)=x := by
  let a := (ordered L).map (fun y=>y-1)
  let w := a++[n]
  have nd' : w.Nodup := pred_append_nodup L n nd bound
  have len0 : a.length = L.length := by simp [a]
  have hi : x<w.length := by simp [w,len0]; omega
  have vv : w[x]=liftLeft L n x := by
    by_cases he : x=L.length
    · have hi' : a.length≤x := by omega
      simp only [w,List.getElem_append_right hi',liftLeft,ite_eq_left he]
      have z : x-a.length=0 := by omega
      simp [z]
    · have hi' : x<a.length := by omega
      have ho : x<L.length := by omega
      simp only [w,List.getElem_append_left hi',a,List.getElem_map,liftLeft,ite_eq_right he,
        valueAt_eq_get L x ho]
  have he := idxOf_get nd' x hi
  rwa [vv] at he

theorem liftRanks_ordered_standard (w : List Nat) :
    liftRanks (ordered w) (standard w)=w := by
  unfold liftRanks
  rw [standard_ranks,List.map_map]
  have eq : w.map ((fun x => (ordered w)[x-1]?.getD 0) ∘ rankOf w)=w.map id := by
    apply List.map_congr_left
    intro x hx
    exact valueAt_rank w x hx
  rw [eq,List.map_id]

end PoweredCatalan.CallanGrowth
