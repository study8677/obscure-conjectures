import InductionDecompose

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords PoweredCatalan.Crossing

def rightStrongRecord (n : Nat) (U : Forest) : List Nat × Nat × Nat :=
  (U.leaves,U.len,(marks (lambda (phi n U))).length)

def rightWeakRecord (n : Nat) (U : Forest) : List Nat × Nat × List Nat :=
  let m := marks (lambda (phi n U))
  (U.leaves,m.length,m.reverse.filter (fun x=>decide (x<U.leaves.headD 0)))

def rightWeakForest (U : Forest) : List Nat × Nat × List Nat :=
  (U.leaves,intrinsic U,U.unaryFirst)

theorem strong_right_all (n : Nat) (h : StrongAt n) :
    ((allForests n).map (rightStrongRecord n)).Perm ((allForests n).map afterThetaStrongForest) := by
  have g := (theta_allForests n).map (rightStrongRecord n)
  rw [List.map_map] at g
  have e : ((allForests n).map (rightStrongRecord n ∘ theta n)) =
      (allForests n).map (afterThetaStrongRecord n) := by
    apply List.map_congr_left
    intro f hf
    simp only [Function.comp_apply,rightStrongRecord,afterThetaStrongRecord,
      phi_theta n f ((allForest_mem _ _).mp hf)]
  rw [e] at g
  exact g.symm.trans (strong_theta_transport n h)

theorem weak_right_all (n : Nat) (h : WeakAt (n+1)) :
    ((allForests (n+1)).map (rightWeakRecord (n+1))).Perm
      ((allForests (n+1)).map rightWeakForest) := by
  apply perm_of_equal_key_fibers _ _ Prod.fst
  intro C
  let T := forestFiber (n+1) Forest.leaves C
  let S := forestFiber (n+1) (fun f=>(theta (n+1) f).leaves) C
  have eqT : (List.filter (fun a : List Nat × Nat × List Nat=>decide (a.1=C))
      ((allForests (n+1)).map rightWeakForest))=T.map rightWeakForest := by
    simp only [List.filter_map,T,forestFiber,Function.comp_def,rightWeakForest]
    rfl
  have eqS : (List.filter (fun a : List Nat × Nat × List Nat=>decide (a.1=C))
      ((allForests (n+1)).map (rightWeakRecord (n+1))))=T.map (rightWeakRecord (n+1)) := by
    simp only [List.filter_map,T,forestFiber,Function.comp_def,rightWeakRecord]
    rfl
  rw [eqT,eqS]
  by_cases emp : T=[]
  · simp [emp]
  · obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil T emp
    have mem := List.mem_filter.mp hf
    have v := (allForest_mem _ _).mp mem.1
    have eq : f.leaves=C := of_decide_eq_true mem.2
    have sorted : C.Pairwise (·<·) := eq ▸ v.2.2
    have non : C≠[] := eq ▸ (Forest.leaves_nonempty_local f (callan_nonempty_of_size v (by omega)))
    have rg : ∀ x∈C, 0<x ∧ x≤n+1 := fun x hx=>label_bounds v _ (Forest.leaf_mem_labels _ _ (eq.symm ▸ hx))
    have ps : (S.map (theta (n+1))).Perm T := by
      have p := (theta_allForests (n+1)).filter (fun f=>decide (f.leaves=C))
      simpa only [List.filter_map,S,T,forestFiber,Function.comp_def] using p
    have pp := ps.map (rightWeakRecord (n+1))
    rw [List.map_map] at pp
    have eS : (S.map (rightWeakRecord (n+1) ∘ theta (n+1))) =
        S.map (fun f=>(C,(marks (lambda f)).length,
          (marks (lambda f)).reverse.filter (fun x=>decide (x<C.headD 0)))) := by
      apply List.map_congr_left
      intro f hf
      have m := List.mem_filter.mp hf
      have ve := (allForest_mem _ _).mp m.1
      have ev : (theta (n+1) f).leaves=C := of_decide_eq_true m.2
      simp only [Function.comp_apply,rightWeakRecord,ev,phi_theta _ _ ve]
    have eT : (T.map rightWeakForest)=T.map (fun f=>(C,intrinsic f,f.unaryFirst)) := by
      apply List.map_congr_left
      intro f hf
      have e : f.leaves=C := of_decide_eq_true (List.mem_filter.mp hf).2
      simp only [rightWeakForest,e]
    rw [eS] at pp
    rw [eT]
    exact pp.symm.trans (by
      simpa only [List.map_map,Function.comp_def] using
        (weak_theta_fiber n h C sorted non rg).map (fun x=>(C,x.1,x.2)))

theorem weak_left_cut_all (n : Nat) (h : WeakAt n) (ok : List Nat→Bool) (d : Nat)
    (bd : ∀ f∈allForests n, ok f.leaves=true → d≤f.leaves.headD 0) :
    (((allForests n).filter (fun f=>ok f.leaves)).map
      (fun f=>(f.leaves,f.rpath,((marks (lambda f)).filter (fun x=>decide (d<x))).length))).Perm
    (((allForests n).filter (fun f=>ok f.leaves)).map
      (fun f=>(f.leaves,f.rpath,intrinsic f -
        (((rooted f).unaryFirst.map Nat.succ).filter (fun x=>decide (x≤d))).length))) := by
  let fn := fun a : WeakRow => (a.1,a.2.1,a.2.2.1-
    (a.2.2.2.filter (fun x=>decide (x≤d))).length)
  have p := (h.filter (fun a=>ok a.1)).map fn
  simp only [List.filter_map,List.map_map,Function.comp_def] at p
  change (((allForests n).filter (fun f=>ok f.leaves)).map (fun f=>fn (weakRecord n f))).Perm
    (((allForests n).filter (fun f=>ok f.leaves)).map (fun f=>fn (weakForest f))) at p
  have e : (((allForests n).filter (fun f=>ok f.leaves)).map (fun f=>fn (weakRecord n f))) =
      (((allForests n).filter (fun f=>ok f.leaves)).map
        (fun f=>(f.leaves,f.rpath,((marks (lambda f)).filter (fun x=>decide (d<x))).length))) := by
    apply List.map_congr_left
    intro f m
    have mv := List.mem_filter.mp m
    have b := bd _ mv.1 mv.2
    simp only [fn,weakRecord,List.filter_filter]
    congr 1
    congr 1
    have eq : ((marks (lambda f)).reverse.filter (fun x=>decide (x≤d)&&decide (x≤f.leaves.headD 0))) =
        ((marks (lambda f)).reverse.filter (fun x=>decide (x≤d))) := by
      apply List.filter_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [eq,List.filter_reverse,List.length_reverse]
    have q := marked_trunc_complement (lambda f) d
    omega
  exact e ▸ p

end PoweredCatalan.CallanGrowth
