import PermutationAscent

namespace PoweredCatalan.CallanGrowth

def upperForest (R : List Nat) (U : Forest) : Forest := U.relabel (liftUpper R)
def lastTree (L : List Nat) (n : Nat) (V : Forest) : Tree :=
  .node (liftLeft L n 0) (V.relabel (liftLeft L n))

theorem sourceAttach_eq (L : List Nat) (n : Nat) (U V : Forest)
    (valid : IsCallan L.length V) :
    sourceAttach L n U V=U.app (.cons (lastTree L n V) .nil) := by
  cases L with
  | nil =>
    have hz : V=.nil := callan_zero_nil valid
    subst V
    rfl
  | cons x xs => rfl

theorem upper_labels (R : List Nat) (U : Forest) (h : IsCallan R.length U) :
    (upperForest R U).labels.Perm (R.map (fun x=>x-1)) := by
  change (U.relabel (liftUpper R)).labels.Perm _
  rw [Forest.labels_relabel]
  exact (h.1.map _).trans (map_upper_range R)

theorem lastTree_labels (L : List Nat) (n : Nat) (V : Forest) (h : IsCallan L.length V) :
    (lastTree L n V).labels.Perm ((L.map (fun x=>x-1))++[n]) := by
  unfold lastTree
  simp only [Tree.labels,Forest.labels_relabel]
  have hmap := (h.1.cons 0).map (liftLeft L n)
  have r : (0::((List.range L.length).map Nat.succ)) = List.range (L.length+1) :=
    (List.range_succ_eq_map).symm
  rw [r,List.range_succ,List.map_append] at hmap
  have he : liftLeft L n L.length=n := by simp [liftLeft]
  simp only [List.map_cons,List.map_nil,he] at hmap
  exact hmap.trans ((map_lower_range L n).append (List.Perm.refl [n]))

theorem upper_increases (R : List Nat) (U : Forest) (h : IsCallan R.length U)
    (nd : R.Nodup) (pos : ∀ x∈R,1<x) : (upperForest R U).increases := by
  apply Forest.increases_relabel _ _ h.2.1
  intro x hx y hy hlt
  have b (z : Nat) (hz : z∈U.labels) : 0<z ∧ z≤R.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hz)
    have h1 := List.mem_range.mp hj
    omega
  exact (liftUpper_order R nd pos x y (b x hx) (b y hy)).mpr hlt

theorem lastTree_increases (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (nd : L.Nodup) (bound : ∀ x∈L,1<x ∧ x≤n) :
    (lastTree L n V).increases := by
  have b (z : Nat) (hz : z∈V.labels) : 0<z ∧ z≤L.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hz)
    have h1 := List.mem_range.mp hj
    omega
  refine ⟨?_,Forest.increases_relabel (liftLeft L n) V h.2.1 ?_⟩
  · intro y hy
    rw [Forest.labels_relabel] at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (liftLeft_order L nd bound 0 x (by omega) (b x hx).2).mpr (b x hx).1
  · intro x hx y hy hxy
    exact (liftLeft_order L nd bound x y (b x hx).2 (b y hy).2).mpr hxy

theorem upper_leaf_order (R : List Nat) (U : Forest) (h : IsCallan R.length U)
    (nd : R.Nodup) (pos : ∀ x∈R,1<x) :
    List.Pairwise (·<·) (upperForest R U).leaves := by
  rw [upperForest,Forest.leaves_relabel,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj e
  have b (z : Nat) (hz : z∈U.leaves) : 0<z ∧ z≤R.length := by
    have hl := Forest.leaf_mem_labels U z hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hl)
    have h1 := List.mem_range.mp hk
    omega
  exact (liftUpper_order R nd pos _ _ (b _ (List.getElem_mem hi)) (b _ (List.getElem_mem hj))).mpr
    ((List.pairwise_iff_getElem.mp h.2.2) i j hi hj e)

theorem lastTree_leaves_nonemptyL (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (hl : L≠[]) :
    (lastTree L n V).leaves=V.leaves.map (liftLeft L n) := by
  have hh : L.length>0 := by cases L <;> simp_all
  have hn : V≠.nil := by
    intro he; subst V
    have h0 := callan_largest_is_leaf h hh
    simp [Forest.leaves] at h0
  cases V with
  | nil => contradiction
  | cons a t =>
    change ((Forest.cons a t).relabel (liftLeft L n)).leaves = _
    exact Forest.leaves_relabel _ _

theorem lastTree_leaves_formula (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V)
    (leaves : L≠[] → V.leaves.Perm (((ascentTops (standard L)).map (fun x=>x-1)) ++ [L.length])) :
    (lastTree L n V).leaves.Perm (((ascentTops L).map (fun x=>x-1)) ++ [n]) := by
  by_cases hl : L=[]
  · subst L
    have he : V=.nil := callan_zero_nil h
    subst V
    simp [lastTree,liftLeft,Forest.relabel,Tree.leaves,ascentTops]
  · rw [lastTree_leaves_nonemptyL L n V h hl]
    have mp := (leaves hl).map (liftLeft L n)
    rw [ascentTops_standard,List.map_append,List.map_cons,List.map_nil,
      List.map_map,List.map_map] at mp
    have liftEq : liftLeft L n L.length=n := by simp [liftLeft]
    rw [liftEq] at mp
    have values :
       (ascentTops L).map ((liftLeft L n ∘ (fun x => x-1)) ∘ rankOf L) =
       (ascentTops L).map (fun x=>x-1) := by
      apply List.map_congr_left
      intro x hx
      have mem := ascentTops_mem L x hx
      have b := rankOf_range L x mem
      have xx : rankOf L x-1≠L.length := by omega
      change liftLeft L n (rankOf L x-1)=x-1
      rw [liftLeft,ite_eq_right xx,valueAt_rank L x mem]
    simpa only [values] using mp

theorem lastTree_leaf_order (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (nd : L.Nodup) (bound : ∀ x∈L,1<x ∧ x≤n) :
    List.Pairwise (·<·) (lastTree L n V).leaves := by
  by_cases ne : L=[]
  · subst L
    have e := callan_zero_nil h; subst V
    simp [lastTree,Forest.relabel,Tree.leaves]
  · rw [lastTree_leaves_nonemptyL L n V h ne,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj e
    have b (z : Nat) (hz : z∈V.leaves) : z≤L.length := by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp (Forest.leaf_mem_labels V z hz))
      have h1 := List.mem_range.mp hk
      omega
    exact (liftLeft_order L nd bound _ _ (b _ (List.getElem_mem hi)) (b _ (List.getElem_mem hj))).mpr
      ((List.pairwise_iff_getElem.mp h.2.2) i j hi hj e)

theorem sourceAttach_valid (L R : List Nat) (n : Nat) (U V : Forest)
    (hn : (L++1::R).length=n) (h : PermWord (L++1::R))
    (cb : CrossBound L R)
    (hU : IsCallan R.length U) (hV : IsCallan L.length V)
    (lV : L≠[] → V.leaves.Perm (((ascentTops (standard L)).map (fun x=>x-1)) ++ [L.length])) :
    IsCallan n (sourceAttach L n (upperForest R U) V) := by
  have nd := split_nodup L R h
  have lb : ∀ x∈L,1<x ∧ x≤n := by
    intro x hx; rw [←hn]
    exact split_bounds L R h x (List.mem_append.mpr (Or.inl hx))
  have rb : ∀ x∈R,1<x ∧ x≤n := by
    intro x hx; rw [←hn]
    exact split_bounds L R h x (List.mem_append.mpr (Or.inr hx))
  rw [sourceAttach_eq L n _ V hV]
  refine ⟨?_,?_,?_⟩
  · simp only [Forest.labels_app,Forest.labels,List.append_nil]
    exact ((upper_labels R U hU).append (lastTree_labels L n V hV)).trans
      (reconstructed_labels L R n hn h)
  · exact Forest.app_increases _ _ (upper_increases R U hU nd.2 (fun x hx=>(rb x hx).1))
      ⟨lastTree_increases L n V hV nd.1 lb,trivial⟩
  · simp only [Forest.leaves_app,Forest.leaves,List.append_nil]
    refine List.pairwise_append.mpr ⟨upper_leaf_order R U hU nd.2 (fun x hx=>(rb x hx).1),
      lastTree_leaf_order L n V hV nd.1 lb,?_⟩
    intro x hx y hy
    rw [upperForest,Forest.leaves_relabel] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hI := Forest.leaf_mem_labels U i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (hU.1.mem_iff.mp hI)
    have hb := List.mem_range.mp hj
    have hR := valueAt_mem R j hb
    have bound := rb _ hR
    have hY := (lastTree_leaves_formula L n V hV lV).mem_iff.mp hy
    rcases List.mem_append.mp hY with htop | hlast
    · obtain ⟨y',hy',rfl⟩ := List.mem_map.mp htop
      have hpos := (lb y' (ascentTops_mem L y' hy')).1
      have hh := cb y' hy' _ hR
      unfold liftUpper
      simp only [Nat.succ_sub_one]
      omega
    · simp only [List.mem_singleton] at hlast
      subst y
      simp only [liftUpper,Nat.succ_sub_one]
      omega

end PoweredCatalan.CallanGrowth
