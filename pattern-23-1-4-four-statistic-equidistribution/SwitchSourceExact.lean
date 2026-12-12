import SwitchSource
import ThetaLeaves

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

theorem parent_path_shift (p : List Nat) (h : p≠[]) (x : Nat) :
    (x :: p.map Nat.succ).getLast?.getD 0 =
      p.getLast?.getD 0 + 1 := by
  rw [List.getLast?_cons,List.getLast?_map]
  cases e : p.getLast? with
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp e))
  | some a => rfl

theorem parent_path_shift_plain (p : List Nat) (h : p≠[]) :
    (p.map Nat.succ).getLast?.getD 0 = p.getLast?.getD 0 + 1 := by
  simpa only [List.getLast?_cons,List.getLast?_map] using
    (show (p.getLast?.map Nat.succ).getD 0 = p.getLast?.getD 0+1 from by
      cases e : p.getLast? with
      | none => exact False.elim (h (List.getLast?_eq_none_iff.mp e))
      | some a => rfl)

theorem parent_gt_of_path (f : Forest) (h : f.rpath≠[])
    (pos : ∀ x∈f.labels,0<x) : 1<parentPlus f := by
  unfold parentPlus
  cases e : f.rpath.getLast? with
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp e))
  | some a =>
    have hp := pos a (Forest.rpath_mem_labels _ _ (List.mem_of_getLast? e))
    simp
    omega

theorem notTop_iff_theta_lacks_one {n : Nat} (f : Forest) (v : IsCallan (n+1) f) :
    (¬TopRoot (n+1) f) ↔ 1∉(theta (n+1) f).leaves := by
  have e := theta_leaf_set (n+1) f v
  simp only [Nat.succ_ne_zero,ite_false] at e
  rw [e.mem_iff,List.mem_cons]
  have no : 1∉(f.leaves.filter (·!=n+1)).map Nat.succ := by
    rintro h
    obtain ⟨x,hx,h⟩ := List.mem_map.mp h
    have hp := labels_positive v x (Forest.leaf_mem_labels _ _ (List.mem_filter.mp hx).1)
    omega
  simp only [no,or_false]
  constructor
  · intro h
    have hp := parent_gt_of_path f (rpath_nonempty_of_notTop v h) (labels_positive v)
    omega
  · intro h e
    exact h (parent_plus_top e).symm

theorem filter_shift (n : Nat) (xs : List Nat) :
    (xs.map Nat.succ).filter (·!=n+1) = (xs.filter (·!=n)).map Nat.succ := by
  rw [List.filter_map]
  congr 1

theorem parent_internal_high (f : Forest) (i c : Nat) (hv : i+c≤f.len)
    (hc : 0<c) (pr : f.rpath≠[]) :
    parentPlus (addInternal f i c)=parentPlus f+1 := by
  rw [parentPlus,addInternal_rpath _ _ _ hv hc]
  split
  · rw [parent_path_shift _ pr]
    rfl
  · rw [parent_path_shift_plain _ pr]
    rfl

theorem parent_internal_low (f : Forest) (i c : Nat) (hv : i+c≤f.len)
    (hc : 0<c) (pr : f.rpath=[]) :
    parentPlus (addInternal f i c)=if i+c=f.len then 2 else 1 := by
  rw [parentPlus,addInternal_rpath _ _ _ hv hc,pr]
  split <;> rfl

theorem theta_internal_high {n : Nat} (f : Forest) (i c : Nat)
    (hv : i+c≤f.len) (hc : 0<c) (hf : IsCallan (n+1) f)
    (h : ¬TopRoot (n+1) f) :
    (theta (n+2) (addInternal f i c)).leaves.Perm
      ((theta (n+1) f).leaves.map Nat.succ) := by
  have a := theta_leaf_set (n+2) _ (addInternal_callan _ hf _ _ hv hc)
  have b := (theta_leaf_set (n+1) f hf).map Nat.succ
  simp only [Nat.succ_ne_zero,ite_false,List.map_cons] at a b
  rw [parent_internal_high _ _ _ hv hc (rpath_nonempty_of_notTop hf h),
    addInternal_leaves _ _ _ hv hc,filter_shift] at a
  exact a.trans b.symm

theorem theta_leaf_high {n : Nat} (f : Forest) (hf : IsCallan (n+1) f)
    (h : ¬TopRoot (n+1) f) :
    (theta (n+2) (addLeaf f)).leaves.Perm
      (2::(theta (n+1) f).leaves.map Nat.succ) := by
  have a := theta_leaf_set (n+2) _ (addLeaf_callan _ hf)
  have b := (theta_leaf_set (n+1) f hf).map Nat.succ
  simp only [Nat.succ_ne_zero,ite_false,List.map_cons] at a b
  have e : parentPlus (addLeaf f)=parentPlus f+1 := by
    rw [parentPlus,addLeaf_rpath,parent_path_shift_plain _ (rpath_nonempty_of_notTop hf h)]
    rfl
  have le : (addLeaf f).leaves=1::f.leaves.map Nat.succ := by
    simp [addLeaf,Forest.leaves,Tree.leaves,Forest.shift_leaves]
  rw [e,le] at a
  simp only [List.filter_cons] at a
  have high : (1 != n+2)=true := by simp
  rw [high,ite_eq_left (show true=true from rfl),filter_shift,List.map_cons] at a
  exact a.trans ((List.Perm.swap 2 (parentPlus f+1) _).trans (b.symm.cons 2))

theorem distinguished_theta_pivot {n : Nat} (f : Forest) (i c : Nat)
    (hv : i+c=(distinguished n f).len) (hc : 0<c) (hf : IsCallan n f) :
    (theta (n+2) (addInternal (distinguished n f) i c)).leaves.Perm
      (2::(f.leaves.map Nat.succ).map Nat.succ) := by
  have h := theta_leaf_set (n+2) _ (addInternal_callan _ (distinguished_valid _ _ hf) i c (by omega) hc)
  simp only [Nat.succ_ne_zero,ite_false] at h
  have low : (distinguished n f).rpath=[] := by
    rw [distinguished,Forest.rpath_app_nonempty _ _ (by intro e; cases e)]
    rfl
  rw [parent_internal_low _ _ _ (by omega) hc low,ite_eq_left hv,
    addInternal_leaves _ _ _ (by omega) hc,filter_shift] at h
  have leaves : (distinguished n f).leaves.filter (·!=n+1)=f.leaves := by
    simp only [distinguished,Forest.leaves_app,Forest.leaves,Tree.leaves,List.append_nil,
      List.filter_append]
    have no : ∀ x∈f.leaves,(x != n+1)=true := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (hf.1.mem_iff.mp (Forest.leaf_mem_labels _ _ hx))
      have b := List.mem_range.mp hj
      simp only [bne_iff_ne]
      omega
    simp [List.filter_eq_self.mpr no]
  rwa [leaves] at h


def HighWord (n : Nat) (C : Nat → Bool) (f : Forest) : Prop :=
  ∀ i, 0<i → i≤n → (i+1∈(theta (n+1) f).leaves ↔ C i=true)

theorem leaf_absolute_pos {n : Nat} {f : Forest} (h : IsCallan n f) :
    ∀ x∈f.leaves, 0<x :=
  fun _ hx => labels_positive h _ (Forest.leaf_mem_labels _ _ hx)

theorem leaf_hi_of_no_one {n : Nat} {C : Nat→Bool} {f : Forest}
    (v : IsCallan (n+1) f) (no : C 1=false) :
    LeafWord (n+1) C (theta (n+1) f) ↔
    (¬ TopRoot (n+1) f) ∧ HighWord n (fun i=>C (i+1)) f := by
  refine ⟨fun h => ⟨(notTop_iff_theta_lacks_one f v).mpr ?_,fun i hi hn=>h (i+1) (by omega) (by omega)⟩,?_⟩
  · intro has
    have q := (h 1 (by omega) (by omega)).mp has
    simp [no] at q
  · rintro ⟨nt,h⟩ i hi hn
    by_cases e : i=1
    · have lacks := (notTop_iff_theta_lacks_one f v).mp nt
      simp [e,no,lacks]
    · simpa only [show i-1+1=i from by omega] using h (i-1) (by omega) (by omega)

theorem high_word_shift {n : Nat} {C : Nat→Bool} {f g : Forest}
    (v : IsCallan (n+1) f) (nt : ¬TopRoot (n+1) f)
    (p : (theta (n+2) g).leaves.Perm ((theta (n+1) f).leaves.map Nat.succ)) :
    HighWord (n+1) C g ↔ C 1=false ∧ HighWord n (fun i=>C (i+1)) f := by
  have eq (i : Nat) : i+1∈(theta (n+2) g).leaves ↔ i∈(theta (n+1) f).leaves := by
    rw [p.mem_iff]
    simp
  have no := (notTop_iff_theta_lacks_one f v).mp nt
  constructor
  · intro h
    have z := h 1 (by omega) (by omega)
    rw [eq] at z
    refine ⟨Bool.eq_false_iff.mpr (fun e=>no (z.mpr e)),?_⟩
    intro i hi hn
    exact (eq (i+1)).symm.trans (h (i+1) (by omega) (by omega))
  · rintro ⟨cz,h⟩ i hi hn
    rw [eq]
    by_cases e : i=1
    · simp [e,cz,no]
    · simpa only [show i-1+1=i from by omega] using h (i-1) (by omega) (by omega)

theorem high_word_shift_cons {n : Nat} {C : Nat→Bool} {f g : Forest}
    (p : (theta (n+2) g).leaves.Perm (2::(theta (n+1) f).leaves.map Nat.succ)) :
    HighWord (n+1) C g ↔ C 1=true ∧ HighWord n (fun i=>C (i+1)) f := by
  have eq (i : Nat) : i+1∈(theta (n+2) g).leaves ↔ i=1 ∨ i∈(theta (n+1) f).leaves := by
    rw [p.mem_iff]
    simp
  constructor
  · intro h
    have z := h 1 (by omega) (by omega)
    rw [eq] at z
    refine ⟨z.mp (Or.inl rfl),?_⟩
    intro i hi hn
    have q := h (i+1) (by omega) (by omega)
    rw [eq] at q
    have ni : i+1≠1 := by omega
    simpa only [ni,false_or] using q
  · rintro ⟨cz,h⟩ i hi hn
    rw [eq]
    by_cases e : i=1
    · simp [e,cz]
    · simp only [e,false_or]
      simpa only [show i-1+1=i from by omega] using h (i-1) (by omega) (by omega)

theorem high_word_pivot {n : Nat} {C : Nat→Bool} {f g : Forest}
    (p : (theta (n+2) g).leaves.Perm (2::(f.leaves.map Nat.succ).map Nat.succ)) :
    HighWord (n+1) C g ↔ C 1=true ∧ LeafWord n (fun i=>C (i+1)) f := by
  have eq (i : Nat) (hi : 0<i) : i+1∈(theta (n+2) g).leaves ↔ i=1 ∨ i-1∈f.leaves := by
    rw [p.mem_iff]
    have e : i=(i-1)+1 := by omega
    have h := in_shifted_leaf f (i-1)
    rw [List.mem_cons]
    rw [show (i+1=2) ↔ i=1 from by omega]
    rw [show i+1∈(f.leaves.map Nat.succ).map Nat.succ ↔ i∈f.leaves.map Nat.succ from by simp]
    rw [←e] at h
    rw [h]
  constructor
  · intro h
    have z := h 1 (by omega) (by omega)
    rw [eq 1 (by omega)] at z
    refine ⟨z.mp (Or.inl rfl),?_⟩
    intro i hi hn
    have q := h (i+1) (by omega) (by omega)
    rw [eq (i+1) (by omega)] at q
    have k : i+1≠1 := by omega
    simpa only [k,false_or,Nat.add_sub_cancel] using q
  · rintro ⟨cz,h⟩ i hi hn
    rw [eq i hi]
    by_cases e : i=1
    · simp [e,cz]
    · simp only [e,false_or]
      simpa only [show i-1+1=i from by omega] using h (i-1) (by omega) (by omega)

theorem theta_lacks_one_of_perm_shift {n : Nat} {g : Forest} {xs : List Nat}
    (p : (theta (n+1) g).leaves.Perm (xs.map Nat.succ))
    (pos : ∀ x∈xs,0<x) (v : IsCallan (n+1) g) : ¬TopRoot (n+1) g := by
  apply (notTop_iff_theta_lacks_one _ v).mpr
  rw [p.mem_iff]
  intro h
  obtain ⟨j,hj,e⟩ := List.mem_map.mp h
  have k := pos j hj
  omega

theorem theta_lacks_one_of_perm_cons_shift {n : Nat} {g : Forest} {xs : List Nat}
    (p : (theta (n+1) g).leaves.Perm (2::xs.map Nat.succ))
    (pos : ∀ x∈xs,0<x) (v : IsCallan (n+1) g) : ¬TopRoot (n+1) g := by
  apply (notTop_iff_theta_lacks_one _ v).mpr
  rw [p.mem_iff,List.mem_cons]
  rintro (e|h)
  · omega
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have k := pos j hj
    omega

theorem rpath_of_top {n : Nat} {f : Forest} (h : TopRoot n f) :
    f.rpath=[] := by
  obtain ⟨L,rfl⟩ := h
  rw [Forest.rpath_app_nonempty _ _ (by intro e; cases e)]
  rfl

theorem smallest_decomp {n : Nat} (f : Forest) (h : IsCallan (n+1) f) :
    (∃ p, IsCallan n p ∧ f=addLeaf p) ∨
    (∃ p b a, IsCallan n p ∧ a<b ∧ b≤p.len ∧ f=wrappedForest p b a) := by
  obtain ⟨L,V,R,rfl⟩ := Forest.split_root f 1 (callan_smallest_is_root_child h (by omega))
  have hq := contract_callan L V R h
  cases V with
  | nil =>
    have eq := leaf_one_first L R h
    subst L
    exact Or.inl ⟨_,hq,(contract_rebuild_leaf R h).symm⟩
  | cons a V =>
    let W:=Forest.cons a V
    let p:=contract L W R
    have eq : p.len=L.len+W.len+R.len := contract_len L W R
    have hp : 0<W.len := by simp [W,Forest.len]
    refine Or.inr ⟨p,p.len-W.len+1,R.len,hq,by omega,by omega,?_⟩
    unfold wrappedForest
    have e1 : (p.len-W.len+1)-1-R.len=L.len := by omega
    have e2 : p.len-(p.len-W.len+1)+1=W.len := by omega
    rw [e1,e2,contract_rebuild_internal L W R h]


theorem top_of_parent_one {n : Nat} {f : Forest} (v : IsCallan (n+1) f)
    (p : parentPlus f=1) : TopRoot (n+1) f := by
  classical
  apply Classical.byContradiction
  intro h
  have hp := parent_gt_of_path f (rpath_nonempty_of_notTop v h) (labels_positive v)
  omega

theorem wrapped_bounds (f : Forest) (b a : Nat) (ab : a<b) (hb : b≤f.len) :
    0<f.len-b+1 ∧ b-1-a+(f.len-b+1)≤f.len ∧
      (b-1-a+(f.len-b+1)=f.len ↔ a=0) := by omega

theorem source_exact (n : Nat) (C : Nat → Bool) (f : Forest) :
    f∈sourceForests n C ↔ IsCallan (n+1) f ∧ (¬TopRoot (n+1) f) ∧ HighWord n C f := by
  induction n generalizing f C with
  | zero =>
    simp only [sourceForests,List.not_mem_nil,false_iff]
    rintro ⟨v,nt,_⟩
    rcases smallest_decomp f v with ⟨p,hp,e⟩|⟨p,b,a,hp,ab,hb,e⟩
    · rw [callan_zero_nil hp] at e
      exact nt ⟨.nil,e⟩
    · rw [callan_zero_nil hp,Forest.len] at hb
      omega
  | succ n ih =>
    let C' := fun i=>C (i+1)
    constructor
    · intro mem
      have gv := source_valid _ _ _ mem
      refine ⟨gv,?_⟩
      by_cases cb : C 1=true
      · simp only [sourceForests,cb,ite_true,List.mem_append] at mem
        rcases mem with al|pi
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp al
          obtain ⟨vp,tp,wp⟩ := (ih C' p).mp hp
          have e := theta_leaf_high p vp tp
          exact ⟨theta_lacks_one_of_perm_cons_shift e
            (leaf_absolute_pos (theta_structure _ _ vp).1) gv, (high_word_shift_cons e).mpr ⟨cb,wp⟩⟩
        · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp pi
          obtain ⟨vp,wp⟩ := (target_exact n C' p).mp hp
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
          let D := distinguished n p
          have le : (j+1)≤D.len := by
            have k := List.mem_range.mp hj
            simp [D,distinguished,Forest.len]; omega
          have hi := wrapped_bounds D (j+1) 0 (by omega) le
          have e := distinguished_theta_pivot p _ _ (hi.2.2.mpr rfl) hi.1 vp
          exact ⟨theta_lacks_one_of_perm_cons_shift e (by
            intro x hx
            obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
            omega) gv, (high_word_pivot e).mpr ⟨cb,wp⟩⟩
      · simp only [sourceForests,cb] at mem
        obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp mem
        obtain ⟨vp,tp,wp⟩ := (ih C' p).mp hp
        obtain ⟨b,a,ab,hb,rfl⟩ := (mem_concreteInterior p f).mp hm
        have hi := wrapped_bounds p b a ab hb
        have e := theta_internal_high p _ _ hi.2.1 hi.1 vp tp
        exact ⟨theta_lacks_one_of_perm_shift e (leaf_absolute_pos (theta_structure _ _ vp).1) gv,
          (high_word_shift vp tp e).mpr ⟨Bool.eq_false_iff.mpr cb,wp⟩⟩
    · rintro ⟨v,nt,word⟩
      rcases smallest_decomp f v with ⟨p,hp,rfl⟩|⟨p,b,a,hp,ab,hb,rfl⟩
      · have hn : ¬TopRoot (n+1) p := by
          intro top
          apply nt (top_of_parent_one v ?_)
          rw [parentPlus,addLeaf_rpath,rpath_of_top top]
          rfl
        have e := theta_leaf_high p hp hn
        obtain ⟨cb,wp⟩ := (high_word_shift_cons e).mp word
        simp only [sourceForests,cb,ite_true,List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨p,(ih _ _).mpr ⟨hp,hn,wp⟩,rfl⟩)
      · have hi := wrapped_bounds p b a ab hb
        by_cases top : TopRoot (n+1) p
        · have az : a=0 := by
            apply Classical.byContradiction
            intro h
            apply nt (top_of_parent_one v ?_)
            unfold wrappedForest
            rw [parent_internal_low _ _ _ hi.2.1 hi.1 (rpath_of_top top),ite_eq_right (fun hEq=>h (hi.2.2.mp hEq))]
          subst a
          obtain ⟨q,rfl⟩ := top
          have vq := remove_top_leaf q hp
          have e := distinguished_theta_pivot q _ _ (hi.2.2.mpr rfl) hi.1 vq
          obtain ⟨cb,wq⟩ := (high_word_pivot e).mp word
          simp only [sourceForests,cb,ite_true,List.mem_append]
          apply Or.inr
          refine List.mem_flatMap.mpr ⟨q,(target_exact n C' q).mpr ⟨vq,wq⟩,?_⟩
          have eq : (distinguished n q).len=q.len+1 := by simp [distinguished,Forest.len]
          unfold concretePivot
          refine List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by change b≤(distinguished n q).len at hb; omega),?_⟩
          rw [show b-1+1=b from by omega]
          rfl
        · have e := theta_internal_high p _ _ hi.2.1 hi.1 hp top
          obtain ⟨cb,wp⟩ := (high_word_shift hp top e).mp word
          have cb' : C 1≠true := by simp [cb]
          simp only [sourceForests,cb']
          exact List.mem_flatMap.mpr ⟨p,(ih _ _).mpr ⟨hp,top,wp⟩,
            (mem_concreteInterior _ _).mpr ⟨b,a,ab,hb,rfl⟩⟩

theorem source_theta_exact (n : Nat) (C : Nat → Bool) (f : Forest) (no : C 1=false) :
    f∈sourceForests n (fun i=>C (i+1)) ↔ IsCallan (n+1) f ∧ LeafWord (n+1) C (theta (n+1) f) := by
  rw [source_exact]
  exact ⟨fun ⟨v,t,w⟩=>⟨v,(leaf_hi_of_no_one v no).mpr ⟨t,w⟩⟩,
    fun ⟨v,w⟩=>⟨v,(leaf_hi_of_no_one v no).mp w⟩⟩

end PoweredCatalan.SwitchWords
