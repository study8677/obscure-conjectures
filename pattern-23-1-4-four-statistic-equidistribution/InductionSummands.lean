import InductionTransfer

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords PoweredCatalan.Crossing

def assemblyLeaves (n : Nat) (L R F C : List Nat) : List Nat :=
  C.map (liftUpper R) ++ (if L=[] then [n+1] else F.map (liftLeft L (n+1)))

def assemblyPath (n : Nat) (L H : List Nat) : List Nat :=
  if L=[] then [] else (0::H).map (liftLeft L (n+1))

theorem assembled_keys (n : Nat) (L R : List Nat) (V U : Forest)
    (vl : IsCallan L.length V) :
    let f := assembled n L R V U
    f.leaves=assemblyLeaves n L R V.leaves U.leaves ∧
    f.rpath=assemblyPath n L V.rpath ∧ f.len=U.len+1 := by
  rw [assembled,sourceAttach_eq _ _ _ _ vl]
  refine ⟨?_,?_,?_⟩
  · rw [Forest.leaves_app,upperForest,Forest.leaves_relabel]
    simp only [Forest.leaves,List.append_nil,assemblyLeaves]
    by_cases h : L=[]
    · subst L
      rw [callan_zero_nil vl]
      rfl
    · rw [ite_eq_right h,lastTree_leaves_nonemptyL _ _ _ vl h]
  · rw [Forest.rpath_app_nonempty _ _ (by intro e; cases e)]
    change (lastTree L (n+1) V).rpath=_
    unfold assemblyPath
    by_cases h : L=[]
    · subst L
      rw [callan_zero_nil vl]
      rfl
    · rw [ite_eq_right h,final_tree_path _ _ _ vl h]
  · simp only [Forest.len_app,Forest.len,upperForest,Forest.relabel_len,Nat.zero_add]

def leftLift (L : List Nat) (V : Forest) := liftRanks L (lambda V)
def rightLift (R : List Nat) (U : Forest) := liftRanks R (lambda (phi R.length U))

theorem lifted_parts (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (v : IsCallan L.length V) (u : IsCallan R.length U) :
    let l := leftLift L V
    let r := rightLift R U
    l.Perm L ∧ r.Perm R ∧ standard l=lambda V ∧
      standard r=lambda (phi R.length U) ∧ ordered l=L ∧ ordered r=R := by
  have l := lambda_valid _ _ v
  have r := lambda_valid _ _ (phi_valid _ _ u)
  have nd := split_nodup _ _ d.normalized
  exact ⟨liftRanks_perm _ _ l.2.1 l.1,liftRanks_perm _ _ r.2.1 r.1,
    standard_liftRanks _ _ l.2.1 l.1 d.sortedL nd.1,standard_liftRanks _ _ r.2.1 r.1 d.sortedR nd.2,
    ordered_liftRanks _ _ l.2.1 l.1 d.sortedL,ordered_liftRanks _ _ r.2.1 r.1 d.sortedR⟩

theorem assembled_record_parts (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (v : IsCallan L.length V) (u : IsCallan R.length U)
    (eligibleV : eligible n L R V.leaves=true)
    (z : Nat) (hz : z∈R) (maxR : ∀ y∈R,y≤z) :
    let f:=assembled n L R V U
    let cut:=L.countP (fun y=>decide (y<z))
    (marks (lambda f)).length =
      (marks (lambda (phi R.length U))).length +
      ((marks (lambda V)).filter (fun x=>decide (cut<x))).length ∧
    (marks (lambda f)).reverse.filter (fun x=>decide (x≤f.leaves.headD 0)) =
      (((marks (lambda (phi R.length U))).reverse.filter (fun x=>decide (x<U.leaves.headD 0))).map
        (fun j=>valueAt R (j-1))) := by
  let l := leftLift L V
  let r := rightLift R U
  obtain ⟨lp,rp,ls,rs,lo,ro⟩ := lifted_parts n L R d V U v u
  have va := (assembled_valid_iff _ _ _ d _ _ v u).mpr eligibleV
  have hw : lambda (assembled n L R V U)=l++1::r := lambda_assembled _ _ _ d _ _ v u va
  have nb := permWord_nodup d.normalized
  have ndR := (List.nodup_append.mp nb).2.1.sublist (List.sublist_cons_self _ _)
  have posR : ∀ y∈R,1<y := fun y hy=>(split_bounds _ _ d.normalized y (List.mem_append_right _ hy)).1
  have out : z∉L := fun hm=>(List.nodup_append.mp nb).2.2 z hm z (List.mem_cons_of_mem _ hz) rfl
  have eA : sourceAttach l (n+1) (upperForest r U) V=assembled n L R V U := by
    rw [upper_of_perm R r rp d.sortedR,attach_of_perm _ _ lp _ _ _ v]
    rfl
  change (marks (lambda (assembled n L R V U))).length = _ ∧ _
  rw [hw]
  refine ⟨?_,?_⟩
  · have h := count_right_split 1 l r z (fun y hy=>posR y (rp.mem_iff.mp hy))
      (rp.mem_iff.mpr hz) (fun y hy=>maxR y (rp.mem_iff.mp hy)) (fun e=>out (lp.mem_iff.mp e))
    rwa [ls,rs,lp.countP_eq] at h
  · have un : IsCallan r.length U := rp.length_eq.symm ▸ u
    have vn : IsCallan l.length V := lp.length_eq.symm ▸ v
    have rN : r≠[] := by
      intro e
      have p : z∈r := rp.mem_iff.mpr hz
      rw [e] at p
      cases p
    have rnp : r.Nodup := rp.nodup_iff.mpr ndR
    have h := attach_weak_marks_ordered l r (n+1) U V un vn rnp
      (fun x hx=>posR x (rp.mem_iff.mp hx)) rN
    rw [eA,rs] at h
    have k : valueAt r=valueAt R := by
      have v : ordered r=R := ro
      funext i
      simp only [valueAt,v,ordered_of_sorted _ d.sortedR]
    rwa [k] at h

theorem split_cut_le (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V : Forest) (v : IsCallan L.length V) (e : eligible n L R V.leaves=true)
    (z : Nat) (hz : z∈R) :
    L.countP (fun y=>decide (y<z)) ≤ V.leaves.headD 0 := by
  by_cases le : L=[]
  · simp [le]
  · let l := leftLift L V
    obtain ⟨p,_,lf⟩ := first_part_word n L R d V v
    have ne : l≠[] := by
      intro h
      have k := p.length_eq
      change l.length=L.length at k
      rw [h] at k
      exact le (List.length_eq_zero_iff.mp k.symm)
    have h : eligible n L R V.leaves=true ↔ CrossBound l R := eligible_iff_cross _ _ _ d _ v
    have g := count_left_below_leaf l z V (lf ne) (fun x hx=>(h.mp e) x hx z hz)
    have vz : V≠.nil := callan_nonempty_of_size v (by cases L <;> simp_all)
    have head := headD_mem_local V.leaves 0 (Forest.leaves_nonempty_local _ vz)
    exact (p.countP_eq _ ) ▸ g _ head


theorem assembled_intrinsic_parts (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (v : IsCallan L.length V) (u : IsCallan R.length U)
    (z : Nat) (hz : z∈R) (maxR : ∀ y∈R,y≤z) :
    intrinsic (assembled n L R V U) =
      intrinsic U + (intrinsic V - (((rooted V).unaryFirst.map Nat.succ).filter
        (fun x=>decide (x≤L.countP (fun y=>decide (y<z))))).length) := by
  have nd := split_nodup _ _ d.normalized
  have posL : ∀ x∈L,1<x ∧ x≤n+1 := by
    intro x hx
    have g := split_bounds _ _ d.normalized x (List.mem_append_left _ hx)
    rwa [permword_size _ _ _ d] at g
  have posR : ∀ x∈R,1<x := fun x hx=>(split_bounds _ _ d.normalized x (List.mem_append_right _ hx)).1
  have out : z∉L := fun hx=>(List.nodup_append.mp (permWord_nodup d.normalized)).2.2
    z hx z (List.mem_cons_of_mem _ hz) rfl
  exact intrinsic_assembly L R (n+1) z U V u v nd.1 nd.2 posL posR hz maxR out

theorem assembled_intrinsic_marks (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (v : IsCallan L.length V) (u : IsCallan R.length U) (nr : R≠[]) :
    ((rooted (assembled n L R V U)).unaryFirst.map Nat.succ) =
        U.unaryFirst.map (fun j=>valueAt R (j-1)) :=
  attach_rooted_marks L R (n+1) U V u v
    (fun x hx=>(split_bounds _ _ d.normalized x (List.mem_append_right _ hx)).1) nr

theorem product_repr {A B C D E G : Type} (left : List A) (right : List B)
    (lo : A→C) (ro : B→D) (build : A→B→E) (wt : E→G) (comb : C→D→G)
    (eq : ∀ a∈left,∀ b∈right,wt (build a b)=comb (lo a) (ro b)) :
    ((left.flatMap (fun a=>right.map (build a))).map wt) =
      PoweredCatalan.FiberProduct.productMap comb (left.map lo) (right.map ro) := by
  unfold PoweredCatalan.FiberProduct.productMap
  rw [List.map_flatMap,List.flatMap_map]
  apply PoweredCatalan.SwitchWords.flatMap_congr_mem
  intro a ha
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun b hb=>eq a ha b hb)

def leftCountRecord (d : Nat) (F : Forest) : List Nat × List Nat × Nat :=
  (F.leaves,F.rpath,((marks (lambda F)).filter (fun x=>decide (d<x))).length)

def leftCountForest (d : Nat) (F : Forest) : List Nat × List Nat × Nat :=
  (F.leaves,F.rpath,intrinsic F -
    (((rooted F).unaryFirst.map Nat.succ).filter (fun x=>decide (x≤d))).length)

theorem split_strong_nonempty (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (z : Nat) (hz : z∈R) (top : ∀ x∈R,x≤z)
    (wl : WeakAt L.length) (sr : StrongAt R.length) :
    ((assembledList n L R).map (strongRecord (n+1))).Perm
      ((assembledList n L R).map strongForest) := by
  let c := L.countP (fun y=>decide (y<z))
  let left := (allForests L.length).filter (fun f=>eligible n L R f.leaves)
  let right := allForests R.length
  let comb (a : List Nat × List Nat × Nat) (b : List Nat × Nat × Nat) : StrongRow :=
    (assemblyLeaves n L R a.1 b.1,assemblyPath n L a.2.1,b.2.1+1,b.2.2+a.2.2)
  have hl : (left.map (leftCountRecord c)).Perm (left.map (leftCountForest c)) :=
    weak_left_cut_all _ wl _ c (fun f hf e=>split_cut_le _ _ _ d f ((allForest_mem _ _).mp hf) e z hz)
  have hr := strong_right_all _ sr
  have e1 : ((assembledList n L R).map (strongRecord (n+1))) =
      PoweredCatalan.FiberProduct.productMap comb (left.map (leftCountRecord c)) (right.map (rightStrongRecord R.length)) := by
    apply product_repr
    intro V hV U hU
    have l := List.mem_filter.mp hV
    have v := (allForest_mem _ _).mp l.1
    have u := (allForest_mem _ _).mp hU
    have k := assembled_keys n L R V U v
    have h := (assembled_record_parts _ _ _ d _ _ v u l.2 z hz top).1
    simp only [strongRecord,comb,leftCountRecord,rightStrongRecord,k.1,k.2.1,k.2.2,h,c]
  have e2 : ((assembledList n L R).map strongForest) =
      PoweredCatalan.FiberProduct.productMap comb (left.map (leftCountForest c)) (right.map afterThetaStrongForest) := by
    apply product_repr
    intro V hV U hU
    have v := (allForest_mem _ _).mp (List.mem_filter.mp hV).1
    have u := (allForest_mem _ _).mp hU
    have k := assembled_keys n L R V U v
    have h := assembled_intrinsic_parts _ _ _ d _ _ v u z hz top
    simp only [strongForest,comb,leftCountForest,afterThetaStrongForest,k.1,k.2.1,k.2.2,h,c]
  rw [e1,e2]
  exact PoweredCatalan.FiberProduct.productMap_perm comb hl hr

theorem split_weak_nonempty (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (z : Nat) (hz : z∈R) (top : ∀ x∈R,x≤z)
    (wl : WeakAt L.length) (wr : WeakAt R.length) :
    ((assembledList n L R).map (weakRecord (n+1))).Perm
      ((assembledList n L R).map weakForest) := by
  let c := L.countP (fun y=>decide (y<z))
  let left := (allForests L.length).filter (fun f=>eligible n L R f.leaves)
  let right := allForests R.length
  let comb (a : List Nat × List Nat × Nat) (b : List Nat × Nat × List Nat) : WeakRow :=
    (assemblyLeaves n L R a.1 b.1,assemblyPath n L a.2.1,b.2.1+a.2.2,
       b.2.2.map (fun j=>valueAt R (j-1)))
  have hl : (left.map (leftCountRecord c)).Perm (left.map (leftCountForest c)) :=
    weak_left_cut_all _ wl _ c (fun f hf e=>split_cut_le _ _ _ d f ((allForest_mem _ _).mp hf) e z hz)
  have hr : (right.map (rightWeakRecord R.length)).Perm (right.map rightWeakForest) := by
    have b : 0<R.length := by cases R <;> simp_all
    have e : R.length=R.length-1+1 := by omega
    dsimp [right]
    rw [e]
    exact weak_right_all _ (e ▸ wr)
  have e1 : ((assembledList n L R).map (weakRecord (n+1))) =
      PoweredCatalan.FiberProduct.productMap comb (left.map (leftCountRecord c)) (right.map (rightWeakRecord R.length)) := by
    apply product_repr
    intro V hV U hU
    have l := List.mem_filter.mp hV
    have v := (allForest_mem _ _).mp l.1
    have u := (allForest_mem _ _).mp hU
    have k := assembled_keys n L R V U v
    have h := assembled_record_parts _ _ _ d _ _ v u l.2 z hz top
    simp only [weakRecord,comb,leftCountRecord,rightWeakRecord,h.1,h.2,c,k.2.1]
    rw [k.1]
  have e2 : ((assembledList n L R).map weakForest) =
      PoweredCatalan.FiberProduct.productMap comb (left.map (leftCountForest c)) (right.map rightWeakForest) := by
    apply product_repr
    intro V hV U hU
    have v := (allForest_mem _ _).mp (List.mem_filter.mp hV).1
    have u := (allForest_mem _ _).mp hU
    have k := assembled_keys n L R V U v
    have h := assembled_intrinsic_parts _ _ _ d _ _ v u z hz top
    have rn : R≠[] := fun e=>by simp [e] at hz
    have hm := assembled_intrinsic_marks _ _ _ d _ _ v u rn
    simp only [weakForest,comb,leftCountForest,rightWeakForest,k.1,k.2.1,h,hm,c]
  rw [e1,e2]
  exact PoweredCatalan.FiberProduct.productMap_perm comb hl hr

end PoweredCatalan.CallanGrowth
