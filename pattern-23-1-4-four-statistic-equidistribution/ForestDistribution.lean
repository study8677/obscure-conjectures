import AttachMarks

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.SwitchWords PoweredCatalan.RightRecords

def allForests : Nat → List Forest
  | 0 => [.nil]
  | n+1 => (allForests n).map addLeaf ++ (allForests n).flatMap concreteInterior

theorem allForest_mem (n : Nat) (f : Forest) : f∈allForests n ↔ IsCallan n f := by
  induction n generalizing f with
  | zero =>
    simp only [allForests,List.mem_singleton]
    exact ⟨fun h=>h.symm ▸ history_callan .empty,callan_zero_nil⟩
  | succ n ih =>
    simp only [allForests,List.mem_append]
    constructor
    · rintro (h|h)
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact addLeaf_callan _ ((ih _).mp hp)
      · obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp h
        obtain ⟨b,a,ab,hb,rfl⟩ := (mem_concreteInterior _ _).mp hf
        have bd := wrapped_bounds p b a ab hb
        exact addInternal_callan _ ((ih _).mp hp) _ _ bd.2.1 bd.1
    · intro v
      rcases smallest_decomp f v with ⟨p,hp,rfl⟩|⟨p,b,a,hp,ab,hb,rfl⟩
      · exact Or.inl (List.mem_map.mpr ⟨p,(ih _).mpr hp,rfl⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨p,(ih _).mpr hp,(mem_concreteInterior _ _).mpr ⟨b,a,ab,hb,rfl⟩⟩)

theorem allForests_nodup (n : Nat) : (allForests n).Nodup := by
  induction n with
  | zero => simp [allForests]
  | succ n ih =>
    simp only [allForests,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply nodup_map_on _ _ ih
      intro p hp q hq eq
      have e := congrArg recoverForest eq
      rw [recover_addLeaf,recover_addLeaf] at e
      exact Option.some.inj e
    · apply nodup_flatMap_disjoint _ _ ih
      · intro p hp
        exact concreteInterior_nodup _ (labels_positive ((allForest_mem n p).mp hp))
      · intro p hp q hq x hx hy
        obtain ⟨b,a,ab,hb,e⟩ := (mem_concreteInterior _ _).mp hx
        obtain ⟨d,c,cd,hd,g⟩ := (mem_concreteInterior _ _).mp hy
        have eq := congrArg recoverForest (e.symm.trans g)
        rw [wrapped_recover _ _ _ ab hb (labels_positive ((allForest_mem n _).mp hp)),
          wrapped_recover _ _ _ cd hd (labels_positive ((allForest_mem n _).mp hq))] at eq
        exact Option.some.inj eq
    · intro x hx y hy e
      obtain ⟨p,hp,pe⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,qe⟩ := List.mem_flatMap.mp hy
      obtain ⟨b,a,ab,hb,eq⟩ := (mem_concreteInterior _ _).mp qe
      have r := congrArg recoverStamp (pe.trans (e.trans eq))
      rw [stamp_addLeaf,wrapped_stamp _ _ _ ab hb (labels_positive ((allForest_mem n _).mp hq))] at r
      contradiction

theorem perm_of_nodup_members {A : Type} (L R : List A)
    (nL : L.Nodup) (nR : R.Nodup) (h : ∀ a, a∈L ↔ a∈R) : L.Perm R := by
  classical
  exact (List.perm_ext_iff_of_nodup nL nR).mpr h

theorem theta_allForests (n : Nat) : ((allForests n).map (theta n)).Perm (allForests n) := by
  apply perm_of_nodup_members
  · apply nodup_map_on _ _ (allForests_nodup _)
    intro p hp q hq eq
    exact theta_injective_valid _ _ _ ((allForest_mem _ _).mp hp) ((allForest_mem _ _).mp hq) eq
  · exact allForests_nodup _
  intro f
  rw [allForest_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (theta_structure _ _ ((allForest_mem _ _).mp ha)).1
  · intro v
    obtain ⟨a,va,eq⟩ := theta_surjective_valid n f v
    exact ⟨a,(allForest_mem _ _).mpr va,eq⟩

theorem sorted_perm_eq (L R : List Nat)
    (l : L.Pairwise (·≤·)) (r : R.Pairwise (·≤·)) (p : L.Perm R) :
    L=R := by
  exact List.Perm.eq_of_pairwise (fun a b _ _ h k=>Nat.le_antisymm h k) l r p

def keyThetaLeaves (n : Nat) (F H : List Nat) : List Nat :=
  if n=0 then [] else ordered ((H.getLast?.getD 0+1) :: (F.filter (·!=n)).map Nat.succ)

theorem theta_leaf_key (n : Nat) (f : Forest) (v : IsCallan n f) :
    (theta n f).leaves=keyThetaLeaves n f.leaves f.rpath := by
  unfold keyThetaLeaves
  have q := theta_leaf_set n f v
  by_cases nz : n=0
  · simp only [nz,ite_true] at q ⊢
    exact List.perm_nil.mp q
  · simp only [nz,ite_false] at q ⊢
    apply sorted_perm_eq
    · exact List.Pairwise.imp (fun h=>Nat.le_of_lt h) (theta_structure _ _ v).1.2.2
    · exact ordered_sorted _
    · exact q.trans (ordered_perm _).symm

def wordOf (C : List Nat) : Nat → Bool := fun i => C.contains i

theorem leafWord_iff_sorted {n : Nat} (f : Forest) (v : IsCallan n f) (C : List Nat)
    (sorted : C.Pairwise (·<·)) (range : ∀ x∈C,0<x ∧ x≤n) :
    LeafWord n (wordOf C) f ↔ f.leaves=C := by
  constructor
  · intro h
    apply sorted_perm_eq _ _ (List.Pairwise.imp (fun h=>Nat.le_of_lt h) v.2.2)
      (List.Pairwise.imp (fun h=>Nat.le_of_lt h) sorted)
    apply perm_of_nodup_members
    · exact v.2.2.imp (fun h=>Nat.ne_of_lt h)
    · exact sorted.imp (fun h=>Nat.ne_of_lt h)
    intro x
    constructor
    · intro hx
      have b := label_bounds v x (Forest.leaf_mem_labels _ _ hx)
      simpa [wordOf] using (h x b.1 b.2).mp hx
    · intro hx
      have b := range x hx
      exact (h x b.1 b.2).mpr (by simpa [wordOf] using hx)
  · rintro e x _ _
    rw [e]
    simp [wordOf]

end PoweredCatalan.CallanGrowth
