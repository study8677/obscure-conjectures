import ForestDistribution

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.SwitchWords PoweredCatalan.RightRecords

abbrev StrongRow := List Nat × List Nat × Nat × Nat
abbrev WeakRow := List Nat × List Nat × Nat × List Nat

def strongRecord (_n : Nat) (f : Forest) : StrongRow :=
  (f.leaves,f.rpath,f.len,(marks (lambda f)).length)

def strongForest (f : Forest) : StrongRow :=
  (f.leaves,f.rpath,f.len,intrinsic f)

def weakRecord (_n : Nat) (f : Forest) : WeakRow :=
  (f.leaves,f.rpath,(marks (lambda f)).length,
    (marks (lambda f)).reverse.filter (fun x=>decide (x≤f.leaves.headD 0)))

def weakForest (f : Forest) : WeakRow :=
  (f.leaves,f.rpath,intrinsic f,(rooted f).unaryFirst.map Nat.succ)

def StrongAt (n : Nat) : Prop :=
  ((allForests n).map (strongRecord n)).Perm ((allForests n).map strongForest)

def WeakAt (n : Nat) : Prop :=
  ((allForests n).map (weakRecord n)).Perm ((allForests n).map weakForest)

def afterThetaStrongRecord (n : Nat) (f : Forest) : List Nat × Nat × Nat :=
  ((theta n f).leaves,(theta n f).len,(marks (lambda f)).length)

def afterThetaStrongForest (f : Forest) : List Nat × Nat × Nat :=
  (f.leaves,f.len,intrinsic f)

def strongThetaLift (n : Nat) (row : StrongRow) : List Nat × Nat × Nat :=
  (keyThetaLeaves n row.1 row.2.1,row.2.2.1,row.2.2.2)

theorem theta_intrinsic (n : Nat) (f : Forest) (v : IsCallan n f) :
    intrinsic (theta n f)=intrinsic f := by
  by_cases h : n=0
  · subst n
    rw [callan_zero_nil v]
    rfl
  · rw [intrinsic_nonempty _ (callan_nonempty_of_size (theta_structure _ _ v).1 (by omega)),
      intrinsic_nonempty _ (callan_nonempty_of_size v (by omega))]
    have w := theta_score n f v
    rw [w]

theorem strong_theta_transport (n : Nat) (h : StrongAt n) :
    ((allForests n).map (afterThetaStrongRecord n)).Perm
      ((allForests n).map afterThetaStrongForest) := by
  have w := h.map (strongThetaLift n)
  rw [List.map_map,List.map_map] at w
  have left : (allForests n).map (strongThetaLift n ∘ strongRecord n)=
      (allForests n).map (afterThetaStrongRecord n) := by
    apply List.map_congr_left
    intro f hf
    have v := (allForest_mem _ _).mp hf
    simp only [Function.comp_apply,strongThetaLift,strongRecord,afterThetaStrongRecord,
      theta_leaf_key _ _ v,(theta_structure _ _ v).2.1]
  have right : (allForests n).map (strongThetaLift n ∘ strongForest)=
      ((allForests n).map (theta n)).map afterThetaStrongForest := by
    rw [List.map_map]
    apply List.map_congr_left
    intro f hf
    have v := (allForest_mem _ _).mp hf
    simp only [Function.comp_apply,strongThetaLift,strongForest,afterThetaStrongForest,
      theta_leaf_key _ _ v,(theta_structure _ _ v).2.1,theta_intrinsic _ _ v]
  rw [left,right] at w
  exact w.trans ((theta_allForests n).map _)

def weakThetaLift (n : Nat) (row : WeakRow) : List Nat × Nat × List Nat :=
  let C := keyThetaLeaves n row.1 row.2.1
  (C,row.2.2.1,row.2.2.2.filter (fun x=>decide (x<C.headD 0)))

theorem weak_theta_pre (n : Nat) (h : WeakAt (n+1)) :
    ((allForests (n+1)).map (fun f =>
      ((theta (n+1) f).leaves,(marks (lambda f)).length,
        (marks (lambda f)).reverse.filter
          (fun x=>decide (x<(theta (n+1) f).leaves.headD 0))))).Perm
    ((allForests (n+1)).map (fun f =>
      ((theta (n+1) f).leaves,intrinsic f,
        ((rooted f).unaryFirst.map Nat.succ).filter
          (fun x=>decide (x<(theta (n+1) f).leaves.headD 0))))) := by
  have w := h.map (weakThetaLift (n+1))
  rw [List.map_map,List.map_map] at w
  have right : (allForests (n+1)).map (weakThetaLift (n+1) ∘ weakForest) =
      (allForests (n+1)).map (fun f =>
        ((theta (n+1) f).leaves,intrinsic f,
          ((rooted f).unaryFirst.map Nat.succ).filter
            (fun x=>decide (x<(theta (n+1) f).leaves.headD 0)))) := by
    apply List.map_congr_left
    intro f hf
    have v := (allForest_mem _ _).mp hf
    simp only [Function.comp_apply,weakThetaLift,weakForest,←theta_leaf_key _ _ v]
  have left : (allForests (n+1)).map (weakThetaLift (n+1) ∘ weakRecord (n+1)) =
      (allForests (n+1)).map (fun f =>
        ((theta (n+1) f).leaves,(marks (lambda f)).length,
          (marks (lambda f)).reverse.filter (fun x=>decide (x<(theta (n+1) f).leaves.headD 0)))) := by
    apply List.map_congr_left
    intro f hf
    have v := (allForest_mem _ _).mp hf
    have cap := theta_leaf_cut_le v
    simp only [Function.comp_apply,weakThetaLift,weakRecord,←theta_leaf_key _ _ v,List.filter_filter]
    congr 1
    congr 1
    apply List.filter_congr
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rwa [left,right] at w


def forestFiber {K : Type} [DecidableEq K] (n : Nat) (key : Forest→K) (k : K) : List Forest :=
  (allForests n).filter (fun f=>decide (key f=k))

theorem fiber_projection {A K O : Type} [DecidableEq K]
    (l r : List A) (ka kb : A→K) (a b : A→O) (k : K)
    (h : (l.map (fun x=>(ka x,a x))).Perm (r.map (fun x=>(kb x,b x)))) :
    ((l.filter (fun x=>decide (ka x=k))).map a).Perm
      ((r.filter (fun x=>decide (kb x=k))).map b) := by
  have g := (h.filter (fun p=>decide (p.1=k))).map Prod.snd
  simpa only [List.filter_map,List.map_map,Function.comp_def] using g

theorem fiber_theta_source (n : Nat) (C : List Nat) (sorted : C.Pairwise (·<·))
    (range : ∀ x∈C,0<x ∧ x≤n+1) :
    (forestFiber (n+1) (fun f=>(theta (n+1) f).leaves) C).Perm
      (thetaSources n (wordOf C)) := by
  apply perm_of_nodup_members _ _ (List.Pairwise.filter _ (allForests_nodup _)) (thetaSources_nodup _ _)
  intro f
  simp only [List.mem_filter,decide_eq_true_eq,allForest_mem,thetaSources_exact]
  constructor
  · rintro ⟨v,e⟩
    exact ⟨v,(leafWord_iff_sorted _ (theta_structure _ _ v).1 _ sorted range).mpr e⟩
  · rintro ⟨v,e⟩
    exact ⟨v,(leafWord_iff_sorted _ (theta_structure _ _ v).1 _ sorted range).mp e⟩

theorem fiber_theta_target (n : Nat) (C : List Nat) (sorted : C.Pairwise (·<·))
    (range : ∀ x∈C,0<x ∧ x≤n) :
    (forestFiber n Forest.leaves C).Perm (targetForests n (wordOf C)) := by
  apply perm_of_nodup_members _ _ (List.Pairwise.filter _ (allForests_nodup _)) (target_nodup _ _)
  intro f
  simp only [List.mem_filter,decide_eq_true_eq,allForest_mem,target_exact]
  constructor
  · rintro ⟨v,e⟩
    exact ⟨v,(leafWord_iff_sorted _ v _ sorted range).mpr e⟩
  · rintro ⟨v,e⟩
    exact ⟨v,(leafWord_iff_sorted _ v _ sorted range).mp e⟩

theorem head_le_mem {C : List Nat} (sorted : C.Pairwise (·<·)) (x : Nat) (hx : x∈C) :
    C.headD 0≤x := by
  cases C with
  | nil => cases hx
  | cons a t =>
    rcases List.mem_cons.mp hx with rfl|ht
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 _ ht)

theorem weak_theta_fiber (n : Nat) (h : WeakAt (n+1))
    (C : List Nat) (sorted : C.Pairwise (·<·)) (non : C≠[])
    (range : ∀ x∈C,0<x ∧ x≤n+1) :
    ((forestFiber (n+1) (fun f=>(theta (n+1) f).leaves) C).map (fun f =>
      ((marks (lambda f)).length,(marks (lambda f)).reverse.filter (fun x=>decide (x<C.headD 0))))).Perm
      ((forestFiber (n+1) Forest.leaves C).map (fun f=>(intrinsic f,f.unaryFirst))) := by
  let S := forestFiber (n+1) (fun f=>(theta (n+1) f).leaves) C
  let T := forestFiber (n+1) Forest.leaves C
  let c := C.headD 0
  have qm := headD_mem_local C 0 non
  have b := range _ qm
  have hbefore := weak_theta_pre n h
  have w := fiber_projection _ _ _ _ _ _ C hbefore
  change (S.map _).Perm (S.map _) at w
  have eqL : (S.map (fun f=>((marks (lambda f)).length,(marks (lambda f)).reverse.filter
      (fun x=>decide (x<(theta (n+1) f).leaves.headD 0))))) =
      (S.map (fun f=>((marks (lambda f)).length,(marks (lambda f)).reverse.filter (fun x=>decide (x<c))))) := by
    apply List.map_congr_left
    intro f hf
    have e := (List.mem_filter.mp hf).2
    simp only [decide_eq_true_eq] at e
    simp only [e,c]
  have eqR : (S.map (fun f=>(intrinsic f,((rooted f).unaryFirst.map Nat.succ).filter
      (fun x=>decide (x<(theta (n+1) f).leaves.headD 0))))) =
      ((S.map (sourceSignature c)).map (fun p=>(p.1+1,p.2))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro f hf
    have e := List.mem_filter.mp hf
    have v := (allForest_mem _ _).mp e.1
    have ee : (theta (n+1) f).leaves=C := of_decide_eq_true e.2
    rw [ee,intrinsic_nonempty _ (callan_nonempty_of_size v (by omega))]
    simp only [Function.comp_apply,sourceSignature_full,c]
  rw [eqL,eqR] at w
  have sw := (exact_fiber_switch n c (wordOf C) b.1
    (fun i _ _ hi=>head_le_mem sorted i (by simpa [wordOf] using hi))
    (by change C.contains c=true; exact List.contains_iff_mem.mpr qm) b.2)
  have p := ((fiber_theta_source n C sorted range).map (sourceSignature c)).trans
    (sw.symm.trans (((fiber_theta_target (n+1) C sorted range).map (targetSignature c)).symm))
  apply w.trans (List.Perm.trans (p.map (fun p=>(p.1+1,p.2))) ?_)
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro f hf
  have ef := List.mem_filter.mp hf
  have v := (allForest_mem _ _).mp ef.1
  have eq : f.leaves=C := of_decide_eq_true ef.2
  simp only [Function.comp_apply,targetSignature_full f v c (congrArg (fun l=>l.headD 0) eq),
    intrinsic_nonempty _ (callan_nonempty_of_size v (by omega))]

end PoweredCatalan.CallanGrowth
