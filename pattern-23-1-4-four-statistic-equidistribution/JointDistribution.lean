import InductionSummands

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords PoweredCatalan.Crossing

theorem sole_left_labels (n : Nat) (L : List Nat) (d : LabelSplit n L []) :
    L=nonminimumLabels n := by
  have p := ((splitLabels_exact n L []).mp ((splitLabel_mem _ _ _).mpr d)).1
  have g : (L++[1]).Perm (1::nonminimumLabels n) := nonminimum_eq n ▸ p
  have h : (1::L).Perm (L++[1]) := by
    simpa only [List.append_nil] using (List.perm_middle (l₁:=L) (l₂:=[]) (a:=1)).symm
  apply sorted_perm_eq _ _ d.sortedL
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h=>by omega))
  · exact (h.trans g).cons_inv

theorem valueAt_sole_left (n : Nat) (L : List Nat) (d : LabelSplit n L []) (i : Nat)
    (hi : i<L.length) : valueAt L i=i+2 := by
  rw [valueAt,ordered_of_sorted _ d.sortedL]
  have eq := sole_left_labels n L d
  subst L
  have hb : i<n := by simpa [nonminimumLabels] using hi
  unfold nonminimumLabels at hi ⊢
  rw [List.getElem?_eq_getElem hi,List.getElem_map,List.getElem_range]
  rfl

theorem liftLeft_sole_left (n : Nat) (L : List Nat) (d : LabelSplit n L []) (i : Nat)
    (hi : i≤L.length) : liftLeft L (n+1) i=i+1 := by
  have size : L.length=n := by simpa using d.size
  by_cases e : i=L.length
  · simp [liftLeft,e,size]
  · rw [liftLeft,ite_eq_right e,valueAt_sole_left n L d i (by omega)]
    omega

theorem assembled_empty_right (n : Nat) (L : List Nat) (d : LabelSplit n L [])
    (V : Forest) (v : IsCallan L.length V) :
    assembled n L [] V .nil=wrapForest V := by
  rw [assembled,sourceAttach_eq _ _ _ _ v]
  change Forest.cons (lastTree L (n+1) V) .nil=wrapForest V
  unfold wrapForest
  congr 1
  change (rooted V).relabel (liftLeft L (n+1))=(rooted V).relabel Nat.succ
  apply Tree.relabel_congr
  intro x hx
  apply liftLeft_sole_left n L d x
  rcases List.mem_cons.mp hx with e|e
  · omega
  · exact (label_bounds v _ e).2

theorem assembled_empty_word (n : Nat) (L : List Nat) (d : LabelSplit n L [])
    (V : Forest) (v : IsCallan L.length V) :
    lambda (assembled n L [] V .nil)=(lambda V).map Nat.succ++[1] := by
  have vu : IsCallan 0 Forest.nil := history_callan .empty
  have w := lambda_assembled n L [] d V .nil v vu ((assembled_valid_iff n L [] d V .nil v vu).mpr rfl)
  rw [w]
  have trunc : liftRanks [] (lambda (phi 0 .nil))=[] := rfl
  unfold splitWord
  change liftRanks L (lambda V) ++ 1 :: liftRanks [] (lambda (phi 0 .nil))=_
  rw [trunc]
  congr 1
  unfold liftRanks
  apply List.map_congr_left
  intro x hx
  have q := lambda_valid _ _ v
  have g := permWord_bounds q.2.1 x hx
  rw [q.1] at g
  have lt : x-1<L.length := by omega
  have eq := valueAt_sole_left n L d (x-1) lt
  rw [valueAt,ordered_of_sorted _ d.sortedL] at eq
  change L[x-1]?.getD 0=x+1
  omega

theorem assembledList_empty_right (n : Nat) (L : List Nat) (d : LabelSplit n L []) :
    assembledList n L []=(allForests L.length).map wrapForest := by
  unfold assembledList
  have E : ((allForests L.length).filter (fun f=>eligible n L [] f.leaves))=allForests L.length := by
    exact List.filter_eq_self.mpr (fun _ _=>rfl)
  rw [E]
  change ((allForests L.length).flatMap (fun V=>[assembled n L [] V .nil]))=_
  rw [←List.map_eq_flatMap]
  apply List.map_congr_left
  intro f hf
  exact assembled_empty_right n L d f ((allForest_mem _ _).mp hf)

theorem wrap_leaf_path (V : Forest) (ne : V≠.nil) :
    (wrapForest V).leaves=V.leaves.map Nat.succ ∧
    (wrapForest V).rpath=1::V.rpath.map Nat.succ ∧ (wrapForest V).len=1 := by
  have h : V.relabel Nat.succ≠.nil := fun h=>ne (by cases V <;> simp_all [Forest.relabel])
  refine ⟨?_,?_,rfl⟩
  · unfold wrapForest
    simp only [Forest.leaves,List.append_nil,Tree.leaves_relabel]
    cases V <;> simp_all [rooted,Tree.leaves,Forest.leaves,List.map_append]
  · change (Tree.node 1 (V.relabel Nat.succ)).rpath=_
    rw [rpath_node_nonempty _ _ h,Forest.rpath_relabel]

def wrappedWeak (a : WeakRow) : WeakRow :=
  (a.1.map Nat.succ,1::a.2.1.map Nat.succ,a.2.2.1+1,1::a.2.2.2.map Nat.succ)

def wrappedStrong (a : WeakRow) : StrongRow :=
  (a.1.map Nat.succ,1::a.2.1.map Nat.succ,1,a.2.2.1+1)

theorem split_both_empty_right (n : Nat) (npos : 0<n) (L : List Nat) (d : LabelSplit n L [])
    (wl : WeakAt L.length) :
    (((assembledList n L []).map (strongRecord (n+1))).Perm ((assembledList n L []).map strongForest)) ∧
    (((assembledList n L []).map (weakRecord (n+1))).Perm ((assembledList n L []).map weakForest)) := by
  have Ln : 0<L.length := by have h := d.size; simp only [List.length_nil,Nat.add_zero] at h; omega
  have hi : ∀ V∈allForests L.length,
      weakRecord (n+1) (wrapForest V)=wrappedWeak (weakRecord L.length V) ∧
      weakForest (wrapForest V)=wrappedWeak (weakForest V) ∧
      strongRecord (n+1) (wrapForest V)=wrappedStrong (weakRecord L.length V) ∧
      strongForest (wrapForest V)=wrappedStrong (weakForest V) := by
    intro V h
    have v := (allForest_mem _ _).mp h
    have ne := callan_nonempty_of_size v Ln
    have k := wrap_leaf_path V ne
    have p := lambda_valid _ _ v
    have pos : ∀ x∈lambda V,0<x := fun x hx=>(permWord_bounds p.2.1 x hx).1
    have e := assembled_empty_word n L d V v
    rw [assembled_empty_right n L d V v] at e
    have w := empty_right_records _ pos
    have m := empty_right_low_records _ (V.leaves.headD 0) pos
    have g := wrap_first_leaf V ne
    have l := List.length_append (as:=(marks (lambda V)).map Nat.succ) (bs:=[1])
    refine ⟨?_,?_,?_,?_⟩
    · unfold weakRecord wrappedWeak
      rw [g,e,m,w,l,List.length_map,k.1,k.2.1]
      rfl
    · simp only [weakForest,wrappedWeak,k.1,k.2.1,wrap_intrinsic,wrap_unary]
    · simp only [strongRecord,wrappedStrong,k.1,k.2.1,k.2.2,e,w,l,List.length_map,weakRecord]
      rfl
    · simp only [strongForest,wrappedStrong,k.1,k.2.1,k.2.2,weakForest,wrap_intrinsic]
  rw [assembledList_empty_right _ _ d]
  constructor
  · rw [List.map_map,List.map_map]
    have p := wl.map wrappedStrong
    rw [List.map_map,List.map_map] at p
    exact (List.Perm.of_eq (List.map_congr_left (fun V h=>(hi V h).2.2.1))).trans
      (p.trans (List.Perm.of_eq (List.map_congr_left (fun V h=>(hi V h).2.2.2.symm))))
  · rw [List.map_map,List.map_map]
    have p := wl.map wrappedWeak
    rw [List.map_map,List.map_map] at p
    exact (List.Perm.of_eq (List.map_congr_left (fun V h=>(hi V h).1))).trans
      (p.trans (List.Perm.of_eq (List.map_congr_left (fun V h=>(hi V h).2.1.symm))))

theorem exists_top (R : List Nat) (nr : R≠[]) : ∃ z∈R,∀ x∈R,x≤z := by
  cases R with
  | nil => contradiction
  | cons a u =>
    by_cases e : u=[]
    · subst u
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨z,hz,top⟩ := exists_top u e
      by_cases az : a≤z
      · exact ⟨z,List.mem_cons_of_mem _ hz,fun x hx=> (List.mem_cons.mp hx).elim (fun h=>h ▸ az) (top x)⟩
      · exact ⟨a,List.mem_cons_self,fun x hx=> (List.mem_cons.mp hx).elim (fun h=>h ▸ Nat.le_refl a)
          (fun hx=>by have g:=top x hx; omega)⟩
termination_by structural R

/-- Joint right-maximum distribution with the three exact Callan signatures,
and the companion distribution on the small record values. -/
theorem joint_induction (N : Nat) : StrongAt N ∧ WeakAt N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    cases N with
    | zero => exact ⟨strongAt_zero,weakAt_zero⟩
    | succ n =>
      by_cases np : n=0
      · subst n; exact ⟨strongAt_one,weakAt_one⟩
      · have per (L R : List Nat) (h : (L,R)∈splitLabels n) :
            (((assembledList n L R).map (strongRecord (n+1))).Perm ((assembledList n L R).map strongForest)) ∧
            (((assembledList n L R).map (weakRecord (n+1))).Perm ((assembledList n L R).map weakForest)) := by
          have d := (splitLabel_mem n L R).mp h
          have le := d.size
          have lo := ih L.length (by omega)
          have up := ih R.length (by omega)
          by_cases rn : R=[]
          · subst R
            exact split_both_empty_right n (by omega) L d lo.2
          · obtain ⟨z,hz,top⟩ := exists_top R rn
            exact ⟨split_strong_nonempty n L R d z hz top lo.2 up.1,
              split_weak_nonempty n L R d z hz top lo.2 up.2⟩
        have p := assembledLists_all n
        refine ⟨?_,?_⟩
        · unfold StrongAt
          apply (p.map (strongRecord (n+1))).symm.trans
          apply List.Perm.trans _ (p.map strongForest)
          rw [List.map_flatMap,List.map_flatMap]
          exact PoweredCatalan.FiberProduct.flatmap_congr _ _ _ (fun ⟨L,R⟩ h=>(per L R h).1)
        · unfold WeakAt
          apply (p.map (weakRecord (n+1))).symm.trans
          apply List.Perm.trans _ (p.map weakForest)
          rw [List.map_flatMap,List.map_flatMap]
          exact PoweredCatalan.FiberProduct.flatmap_congr _ _ _ (fun ⟨L,R⟩ h=>(per L R h).2)

end PoweredCatalan.CallanGrowth
