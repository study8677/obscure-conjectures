import ThetaInduction
import ThetaCaseThree

namespace PoweredCatalan.CallanGrowth

mutual
  theorem Tree.unary_mem_labels (t : Tree) (x : Nat) (h : x∈t.unaryFirst) : x∈t.labels := by
    cases t with
    | node y f =>
      cases f with
      | nil => simp [Tree.unaryFirst] at h
      | cons a f =>
        cases f with
        | nil =>
          rcases List.mem_cons.mp h with hh|hh
          · simp [Tree.labels,hh]
          · have ha := Tree.unary_mem_labels a x hh
            simp [Tree.labels,Forest.labels,ha]
        | cons b f =>
          have ha := Tree.unary_mem_labels a x h
          simp [Tree.labels,Forest.labels,ha]
  theorem Forest.unary_mem_labels (f : Forest) (x : Nat) (h : x∈f.unaryFirst) : x∈f.labels := by
    cases f with
    | nil => simp [Forest.unaryFirst] at h
    | cons a r =>
      have ha := Tree.unary_mem_labels a x h
      simp [Forest.labels,ha]
end

theorem suppressed_one_zero (f : Forest) (h : ∀ x∈f.labels,1<x) :
    suppressed 1 f.unaryFirst=0 := by
  unfold suppressed
  have he : f.unaryFirst.countP (fun x => decide (x≤1)) =
      f.unaryFirst.countP (fun _ => false) := by
    apply List.countP_congr
    intro x hx
    have ht := h x (Forest.unary_mem_labels f x hx)
    simp [show ¬x≤1 by omega]
  simp [he]

theorem suppression_at_internal_one {n : Nat} (L C R : Forest) (hc : C≠.nil)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) :
    suppressed 1 (L.app (.cons (.node 1 C) R)).unaryFirst =
      if L.len=0 ∧ C.len=1 then 1 else 0 := by
  have raw := contract_raw_min L C R h
  have hl : ∀ x∈L.labels,1<x := fun y hy => raw y (by simp [hy])
  have hC : ∀ x∈C.labels,1<x := fun y hy => raw y (by simp [hy])
  cases L with
  | nil =>
    simp only [Forest.len,true_and]
    cases C with
    | nil => contradiction
    | cons a t =>
      have hs := suppressed_one_zero (.cons a t) hC
      change suppressed 1 a.unaryFirst=0 at hs
      cases t with
      | nil =>
        change suppressed 1 (1::a.unaryFirst) = if (Forest.cons a .nil).len=1 then 1 else 0
        have hn : a.unaryFirst.countP (fun x => decide (x≤1))=0 := hs
        unfold suppressed
        rw [List.countP_cons,hn]
        rfl
      | cons b t =>
        have h1 : (Forest.cons a (.cons b t)).len≠1 := by simp [Forest.len]
        simpa [Forest.app,Forest.unaryFirst,Tree.unaryFirst,h1] using hs
  | cons a l =>
    have he : (Forest.cons a l).len≠0 := by simp [Forest.len]
    rw [Forest.unaryFirst_app _ _ (by intro h; cases h),ite_eq_right (fun h => he h.1)]
    exact suppressed_one_zero (.cons a l) hl

theorem mark_bump (k x p : Nat) (hx : 0<x) (hp : 0<p) :
    markHead k (bumpAfterOne x) (some (p+1)) = markHead k x (some p) := by
  by_cases h : x=1
  · subst x
    simp [markHead,bumpAfterOne,show p≠0 by omega]
  · simp [markHead,bumpAfterOne,h]

mutual
  theorem Tree.bump_score (t : Tree) (p : Nat) (hp : 0<p)
      (pos : ∀ x∈t.labels,0<x) (leaf : ∀ x∈t.leaves,1<x) :
      (t.relabel bumpAfterOne).score (some (p+1))=t.score (some p) := by
    cases t with
    | node x C =>
      have hx := pos x (by simp [Tree.labels])
      have hc : ∀ y∈C.labels,0<y := fun y hy => pos y (by simp [Tree.labels,hy])
      have hl : ∀ y∈C.leaves,1<y := by
        intro y hy
        cases C with
        | nil => simp [Forest.leaves] at hy
        | cons a t => exact leaf y hy
      simp [Tree.relabel,Tree.score,mark_bump _ _ _ hx hp,Forest.bump_score C p hp hc hl]
  theorem Forest.bump_score (f : Forest) (p : Nat) (hp : 0<p)
      (pos : ∀ x∈f.labels,0<x) (leaf : ∀ x∈f.leaves,1<x) :
      (f.relabel bumpAfterOne).score (some (p+1))=f.score (some p) := by
    cases f with
    | nil => rfl
    | cons a t =>
      have pa : ∀ x∈a.labels,0<x := fun x hx => pos x (by simp [Forest.labels,hx])
      have la : ∀ x∈a.leaves,1<x := fun x hx => leaf x (by simp [Forest.leaves,hx])
      have pt : ∀ x∈t.labels,0<x := fun x hx => pos x (by simp [Forest.labels,hx])
      have lt : ∀ x∈t.leaves,1<x := fun x hx => leaf x (by simp [Forest.leaves,hx])
      have hA : 1<a.lastLeaf := la _ a.lastLeaf_mem
      have hu : bumpAfterOne a.lastLeaf=a.lastLeaf+1 := by simp [bumpAfterOne,show a.lastLeaf≠1 by omega]
      have ht := Forest.bump_score t a.lastLeaf (by omega) pt lt
      simp only [Forest.relabel,Forest.score,Tree.last_relabel,hu,Tree.bump_score a p hp pa la]
      rw [ht]
end

theorem thetaRotate_score {n : Nat} (u L C R : Forest)
    (he : u=L.app (.cons (.node 1 C) R)) (hc : C≠.nil) (h : IsCallan (n+1) u) :
    (thetaRotate u).score none=u.score none := by
  have valid : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := he ▸ h
  have nl : 1∉u.leaves := by rw [he]; exact internal_no_leaf_one L C R hc valid
  have leaf : ∀ x∈u.leaves,1<x := by
    intro x hx
    have hp := labels_positive h x (Forest.leaf_mem_labels _ _ hx)
    have hn : x≠1 := fun hh => nl (hh ▸ hx)
    omega
  have expS : (expandedOne u).score none=u.score (some 1) := by
    have hh := Forest.bump_score u 1 (by omega) (labels_positive h) leaf
    simpa [expandedOne,Forest.score,Tree.score,Tree.lastLeaf,Forest.len,markHead,Forest.after] using hh
  obtain ⟨P,X,V,Y,S,hsh,hno,hp,hv⟩ := expanded_shape u L C R he hc h
  have rot := thetaRotate_eq u P X V Y S hsh hno
  have expandedValid := expanded_callan u h nl
  have hb := hsh ▸ expandedValid
  have hx : 1<X.lastLeaf := by
    have hh : X.lastLeaf ∈ (expandedOne u).leaves := by
      rw [hsh]
      simp [rotateBefore,Forest.leaves,Tree.lastLeaf_mem]
    rw [expanded_leaves u h nl] at hh
    rcases List.mem_cons.mp hh with e|e
    · omega
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp e
      have ho := leaf v hv
      omega
  have hP : ∀ a∈P.leaves,1<a := by
    intro a ha
    have hm : a∈(expandedOne u).leaves := by
      rw [hsh]
      simp [rotateBefore,ha]
    rw [expanded_leaves u h nl] at hm
    rcases List.mem_cons.mp hm with e|e
    · omega
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp e
      have ho := leaf v hv
      omega
  have rscore := rotate_score_recovery P X V Y S hx hP
  have eq0 : V.len=0 ↔ C.len=1 := by omega
  rw [← rot,← hsh,expS] at rscore
  simp only [eq0,hp] at rscore
  have thresh := Forest.threshold_split u 1
  have supr := suppression_at_internal_one L C R hc valid
  rw [← he] at supr
  rw [supr] at thresh
  rw [thresh]
  by_cases hL : L.len=0 <;> by_cases hC : C.len=1 <;> simp_all

theorem theta_score (n : Nat) (f : Forest) (h : IsCallan n f) :
    (theta n f).score none=f.score none := by
  classical
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    by_cases high : TopRoot (n+1) f
    · obtain ⟨L,rfl⟩ := high
      exact theta_case1_score n L h
    · rw [theta_other n f high]
      obtain ⟨L,C,R,hs⟩ := splitLabel_exists f 1 (callan_smallest_is_root_child h (by omega))
      have e := splitLabel_sound f 1 L C R hs
      have hv : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := e ▸ h
      let Q:=contract L C R
      have hQ : IsCallan n Q := contract_callan L C R hv
      have recr :=  ih Q hQ
      have ht := theta_structure n Q hQ
      cases C with
      | nil =>
        have hL := leaf_one_first L R hv
        subst L
        have qnt : ¬TopRoot n Q := fun htop => high (e.symm ▸ prepended_top_forward n R hv htop)
        have npos : 0<n := by
          by_cases z : n=0
          · subst n
            have hh := callan_zero_nil hQ
            have he := contract_rebuild_leaf R hv
            change addLeaf Q = .cons (.node 1 .nil) R at he
            rw [hh] at he
            exact False.elim (high ⟨.nil,e.trans he.symm⟩)
          · omega
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨A,B,D,ho⟩ := Forest.split_root (theta (n+1) Q) 1
            (callan_smallest_is_root_child ht.1 (by omega))
          have hn : B≠.nil := by
            intro hb
            subst B
            have v : IsCallan (n+1) (A.app (.cons (.node 1 .nil) D)) := ho ▸ ht.1
            have hA := leaf_one_first A D v
            subst A
            exact qnt (ht.2.2.mp ⟨D,ho⟩)
          simp only [thetaBody,hs]
          change (thetaRotate (theta (n+1) Q)).score none=f.score none
          have hr := thetaRotate_score _ A B D ho hn ht.1
          have orig : f=addLeaf Q := e.trans (contract_rebuild_leaf R hv).symm
          rw [hr,recr,orig,addLeaf_score Q (labels_positive hQ)]
      | cons a C =>
        simp only [thetaBody,hs]
        change (addInternal (theta n Q) L.len (Forest.cons a C).len).score none=f.score none
        rw [e]
        exact theta_case2_score_local L (.cons a C) R _ hv (by simp [Forest.len])
          ht.2.1 recr (labels_positive ht.1)

end PoweredCatalan.CallanGrowth
