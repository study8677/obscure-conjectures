import SwitchSourceExact

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

theorem distinguished_injective (n : Nat) :
    ∀ {f g}, distinguished n f=distinguished n g → f=g := by
  intro f g eq
  have he := congrArg Forest.popLast eq
  simp only [distinguished,popLast_append,Option.some.injEq,Prod.mk.injEq] at he
  exact he.1

theorem source_nodup (n : Nat) (C : Nat → Bool) : (sourceForests n C).Nodup := by
  induction n generalizing C with
  | zero => simp [sourceForests]
  | succ n ih =>
    let C' := fun i=>C (i+1)
    by_cases hc : C 1=true
    · simp only [sourceForests,hc,ite_true,List.nodup_append]
      change ((sourceForests n C').map addLeaf).Nodup ∧
        ((targetForests n C').flatMap (concretePivot n)).Nodup ∧ _
      refine ⟨?_,?_,?_⟩
      · apply nodup_map_on _ _ (ih _)
        intro a ha b hb e
        have eq := congrArg recoverForest e
        rw [recover_addLeaf,recover_addLeaf] at eq
        exact Option.some.inj eq
      · apply nodup_flatMap_disjoint _ _ (target_nodup n C')
        · intro f hf
          unfold concretePivot
          apply nodup_map_on _ _ List.nodup_range
          intro a ha b hb e
          have pos := distinguished_labels_positive n f (labels_positive (target_valid n _ _ hf))
          have eq := congrArg recoverStamp e
          have he : (distinguished n f).len=f.len+1 := by simp [distinguished,Forest.len]
          have aa := List.mem_range.mp ha
          have bb := List.mem_range.mp hb
          rw [wrapped_stamp _ _ _ (by omega) (by omega) pos,
            wrapped_stamp _ _ _ (by omega) (by omega) pos] at eq
          have e1 := (Prod.mk.inj (Option.some.inj eq)).2
          omega
        · intro f hf g hg x hx hy
          obtain ⟨i,hi,hx⟩ := List.mem_map.mp hx
          obtain ⟨j,hj,hy⟩ := List.mem_map.mp hy
          have eq := congrArg recoverForest (hx.trans hy.symm)
          have leF : (distinguished n f).len=f.len+1 := by simp [distinguished,Forest.len]
          have leG : (distinguished n g).len=g.len+1 := by simp [distinguished,Forest.len]
          have aa := List.mem_range.mp hi
          have bb := List.mem_range.mp hj
          rw [wrapped_recover _ _ _ (by omega) (by omega)
            (distinguished_labels_positive n f (labels_positive (target_valid n _ _ hf))),
            wrapped_recover _ _ _ (by omega) (by omega)
            (distinguished_labels_positive n g (labels_positive (target_valid n _ _ hg)))] at eq
          exact distinguished_injective n (Option.some.inj eq)
      · intro x hx y hy e
        obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hy
        obtain ⟨j,hj,eb⟩ := List.mem_map.mp hh
        have hz := congrArg recoverStamp (ea.trans (e.trans eb.symm))
        have le : (distinguished n b).len=b.len+1 := by simp [distinguished,Forest.len]
        have bb := List.mem_range.mp hj
        rw [stamp_addLeaf,wrapped_stamp _ _ _ (by omega) (by omega)
            (distinguished_labels_positive n b (labels_positive (target_valid n _ _ hb)))] at hz
        contradiction
    · simp only [sourceForests,hc]
      apply nodup_flatMap_disjoint _ _ (ih C')
      · intro a ha
        exact concreteInterior_nodup _ (labels_positive (source_valid n _ _ ha))
      · intro a ha b hb x hx hy
        obtain ⟨d,i,hib,hdb,e⟩ := (mem_concreteInterior a x).mp hx
        obtain ⟨d',i',hib',hdb',e'⟩ := (mem_concreteInterior b x).mp hy
        have eq := congrArg recoverForest (e.symm.trans e')
        rw [wrapped_recover _ _ _ hib hdb (labels_positive (source_valid n _ _ ha)),
          wrapped_recover _ _ _ hib' hdb' (labels_positive (source_valid n _ _ hb))] at eq
        exact Option.some.inj eq

def thetaSources (n : Nat) (C : Nat→Bool) : List Forest :=
  if C 1 then (targetForests n (fun i=>C (i+1))).map (distinguished n)
  else sourceForests n (fun i=>C (i+1))

theorem theta_distinguished {n : Nat} (f : Forest) (_v : IsCallan n f) :
    (theta (n+1) (distinguished n f)).leaves=1::f.leaves.map Nat.succ := by
  simp [theta,distinguished,popLast_append,addLeaf,Forest.leaves,Tree.leaves,Forest.shift_leaves]

theorem thetaSources_exact (n : Nat) (C : Nat→Bool) (f : Forest) :
    f∈thetaSources n C ↔ IsCallan (n+1) f ∧ LeafWord (n+1) C (theta (n+1) f) := by
  by_cases hc : C 1=true
  · simp only [thetaSources,hc,ite_true]
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      have ⟨v,w⟩ := (target_exact n _ a).mp ha
      refine ⟨distinguished_valid _ _ v,?_⟩
      intro i hi hn
      rw [theta_distinguished a v,List.mem_cons]
      by_cases e : i=1
      · simp [e,hc]
      · simp only [e,false_or]
        have eq : i-1+1=i := by omega
        have hM := in_shifted_leaf a (i-1)
        rw [eq] at hM
        exact hM.trans (by simpa only [eq] using w (i-1) (by omega) (by omega))
    · rintro ⟨v,w⟩
      have top : TopRoot (n+1) f := by
        apply Classical.byContradiction
        intro nt
        have h := (notTop_iff_theta_lacks_one f v).mp nt
        exact h ((w 1 (by omega) (by omega)).mpr hc)
      obtain ⟨a,rfl⟩ := top
      have av := remove_top_leaf a v
      refine List.mem_map.mpr ⟨a,(target_exact n _ a).mpr ⟨av,?_⟩,rfl⟩
      intro i hi hn
      change LeafWord (n+1) C (theta (n+1) (distinguished n a)) at w
      have h := w (i+1) (by omega) (by omega)
      rw [theta_distinguished a av,List.mem_cons,in_shifted_leaf] at h
      have neq : i+1≠1 := by omega
      simpa only [neq,false_or] using h
  · simp only [thetaSources,hc]
    exact source_theta_exact n C f (Bool.eq_false_iff.mpr hc)

theorem thetaSources_nodup (n : Nat) (C : Nat→Bool) : (thetaSources n C).Nodup := by
  by_cases hc : C 1=true
  · simp only [thetaSources,hc,ite_true]
    exact nodup_map_on _ _ (target_nodup n _) (fun _ _ _ _ e=>distinguished_injective n e)
  · simp only [thetaSources,hc]
    exact source_nodup _ _

def targetSignature (cutoff : Nat) (f : Forest) : Output := output (readState 0 cutoff f)

def sourceSignature (cutoff : Nat) (f : Forest) : Output :=
  if 1<cutoff then outputRoot (readState 1 cutoff f) else (f.score none,[])

/-- The conditional switch on the exact theta leaf fiber, each forest counted once. -/
theorem exact_fiber_switch (n cutoff : Nat) (C : Nat→Bool)
    (positive : 0<cutoff)
    (bound : ∀ i, 0<i → i≤n+1 → C i=true → cutoff≤i)
    (attained : C cutoff=true) (_within : cutoff≤n+1) :
    ((targetForests (n+1) C).map (targetSignature cutoff)).Perm
      ((thetaSources n C).map (sourceSignature cutoff)) := by
  by_cases hc : C 1=true
  · have eq : cutoff=1 := by have e := bound 1 (by omega) (by omega) hc; omega
    subst cutoff
    simp only [thetaSources,targetForests,hc,ite_true,List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro f hf
    simp [Function.comp_apply,targetSignature,sourceSignature,readState,output,lowMarks,
      addLeaf_unaryFirst, addLeaf_score f (labels_positive (target_valid n _ _ hf)),distinguished_score]
  · have gt : 1<cutoff := by
      by_cases h : cutoff=1
      · subst cutoff
        contradiction
      · omega
    rw [thetaSources,ite_eq_right hc]
    unfold targetSignature sourceSignature
    simp only [gt,ite_true]
    simpa only [List.map_map,Function.comp_def] using concrete_switch_without_one n cutoff C (Bool.eq_false_iff.mpr hc) gt bound

end PoweredCatalan.SwitchWords
