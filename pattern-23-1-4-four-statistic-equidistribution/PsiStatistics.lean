import PermutationMinima

namespace PoweredCatalan.CallanGrowth

theorem final_tree_path (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (non : L≠[]) :
    (lastTree L n V).rpath=(0::V.rpath).map (liftLeft L n) := by
  have pos : 0<L.length := by cases L <;> simp_all
  have vn : V≠.nil := by
    intro e
    subst V
    have hh := callan_largest_is_leaf h pos
    simp [Forest.leaves] at hh
  have cn : V.relabel (liftLeft L n) ≠ .nil := by
    intro he
    have len := Forest.relabel_len (liftLeft L n) V
    rw [he,Forest.len] at len
    exact vn ((Forest.len_eq_zero V).mp len.symm)
  change (Tree.node (liftLeft L n 0) (V.relabel (liftLeft L n))).rpath=_
  rw [rpath_node_nonempty _ _ cn,Forest.rpath_relabel]
  rfl

theorem assembled_path (L : List Nat) (n : Nat) (U V : Forest)
    (hV : IsCallan L.length V) (positive : ∀ x∈L,0<x)
    (pv : L≠[] → (0::V.rpath).map Nat.succ=revLeftMins (standard L)) :
    (0::(sourceAttach L n U V).rpath).map Nat.succ = 1::revLeftMins L := by
  rw [sourceAttach_eq L n U V hV,Forest.rpath_app_nonempty _ _ (by intro h; cases h)]
  change List.map Nat.succ (0 :: (lastTree L n V).rpath) = _
  by_cases hl : L=[]
  · subst L
    have hv : V=.nil := callan_zero_nil hV
    subst V
    rfl
  · rw [final_tree_path L n V hV hl]
    have p0 : revLeftMins (standard L)=(revLeftMins L).map (rankOf L) :=
      revLeftMins_standard L
    have e := pv hl
    rw [List.map_cons,List.map_map]
    congr 1
    -- Use the shifted old path ranks via liftLeft.
    let proj := fun x : Nat => (liftLeft L n (x-1))+1
    have pe : ((0::V.rpath).map Nat.succ).map proj =
        (0::V.rpath).map (Nat.succ ∘ liftLeft L n) := by
      rw [List.map_map]
      rfl
    rw [←pe,e,p0,List.map_map]
    have hEq : (revLeftMins L).map (proj ∘ rankOf L)=(revLeftMins L).map id := by
      apply List.map_congr_left
      intro x hx
      have xm := revLeftMins_subset L x hx
      have b := rankOf_range L x xm
      have nl : rankOf L x-1≠L.length := by omega
      change liftLeft L n (rankOf L x-1)+1=x
      rw [liftLeft,ite_eq_right nl,valueAt_rank L x xm]
      -- Positivity of L is needed after subtracting one.
      have _ := positive x xm
      omega
    simpa only [List.map_id] using hEq

theorem parent_of_exact_path (p : List Nat) (U : Forest)
    (path : (0::U.rpath).map Nat.succ=revLeftMins p) :
    parentPlus U=p.head?.getD 1 := by
  have he := congrArg List.getLast? path
  rw [revLeftMins_last] at he
  simp only [List.map_cons,List.getLast?_cons,List.getLast?_map] at he
  rw [←he]
  unfold parentPlus
  cases U.rpath.getLast? <;> rfl

theorem upper_theta_leaf_formula (R : List Nat) (U : Forest)
    (hU : IsCallan R.length U)
    (path : R≠[] → (0::U.rpath).map Nat.succ=revLeftMins (standard R))
    (leaf : R≠[] → U.leaves.Perm (((ascentTops (standard R)).map (fun x=>x-1))++[R.length])) :
    (upperForest R (theta R.length U)).leaves.Perm ((R.head?.toList++ascentTops R).map (fun x=>x-1)) := by
  cases R with
  | nil =>
    have e := callan_zero_nil hU
    subst U
    rfl
  | cons r Rs =>
    let R:=r::Rs
    have non : R≠[] := by simp [R]
    have p0 := parent_of_exact_path (standard R) U (path non)
    have p1 : parentPlus U=rankOf R r := by
      rw [p0,standard_ranks]
      rfl
    have thc := theta_leaf_set R.length U hU
    have hh : R.length≠0 := by simp [R]
    simp only [hh,ite_false] at thc
    have f1 := (leaf non).filter (·!=R.length)
    have filt : ((ascentTops (standard R)).map (fun x=>x-1)).filter (·!=R.length) =
        ((ascentTops (standard R)).map (fun x=>x-1)) := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hm := ascentTops_mem (standard R) y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (by simpa only [standard_ranks] using hm :
          y∈R.map (rankOf R))
      have bound := rankOf_range R z hz
      simp [show rankOf R z-1≠R.length by omega]
    have flt : List.filter (·!=R.length) (((ascentTops (standard R)).map (fun x=>x-1))++[R.length]) =
        ((ascentTops (standard R)).map (fun x=>x-1)) := by simp [List.filter_append,filt]
    rw [flt] at f1
    have perm := (f1.map Nat.succ).cons (parentPlus U)
    have full := (thc.trans perm).map (liftUpper R)
    rw [upperForest,Forest.leaves_relabel]
    simp only [List.map_cons,List.map_map,p1] at full
    have first : liftUpper R (rankOf R r)=r-1 := by
      unfold liftUpper
      rw [valueAt_rank R r (by simp [R])]
    rw [first,ascentTops_standard,List.map_map] at full
    have e : (ascentTops R).map ((liftUpper R ∘ Nat.succ ∘ (fun x=>x-1)) ∘ rankOf R)=
        (ascentTops R).map (fun x=>x-1) := by
      apply List.map_congr_left
      intro x hx
      have mx := ascentTops_mem R x hx
      have br := rankOf_range R x mx
      change liftUpper R (rankOf R x-1+1)=x-1
      have eq : rankOf R x-1+1=rankOf R x := by omega
      rw [eq,liftUpper,valueAt_rank R x mx]
    rw [e] at full
    exact full

theorem attach_full_leaves (L R : List Nat) (n : Nat) (U V : Forest)
    (hV : IsCallan L.length V)
    (uL : (upperForest R U).leaves.Perm ((R.head?.toList++ascentTops R).map (fun x=>x-1)))
    (vL : L≠[] → V.leaves.Perm (((ascentTops (standard L)).map (fun x=>x-1))++[L.length]))
    (lp : ∀ x∈L,1<x) (rp : ∀ x∈R,1<x) :
    (sourceAttach L n (upperForest R U) V).leaves.Perm
      (((ascentTops (L++1::R)).map (fun x=>x-1))++[n]) := by
  rw [sourceAttach_eq L n _ V hV]
  simp only [Forest.leaves_app,Forest.leaves,List.append_nil]
  have pv := lastTree_leaves_formula L n V hV vL
  have hc := uL.append pv
  rw [tops_split L R lp rp,List.map_append]
  refine hc.trans ?_
  have turn := (List.perm_append_comm
    (l₁ := (R.head?.toList++ascentTops R).map (fun x=>x-1))
    (l₂ := (ascentTops L).map (fun x=>x-1))).append_right [n]
  simpa [List.append_assoc] using turn

end PoweredCatalan.CallanGrowth
