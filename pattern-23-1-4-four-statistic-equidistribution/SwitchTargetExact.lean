import SwitchTarget
import ThetaExpansion

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

def LeafWord (n : Nat) (C : Nat → Bool) (f : Forest) : Prop :=
  ∀ i, 0<i → i≤n → (i∈f.leaves ↔ C i=true)

theorem in_shifted_leaf (f : Forest) (i : Nat) :
    i+1 ∈ f.leaves.map Nat.succ ↔ i∈f.leaves := by
  simp

theorem shifted_no_one (f : Forest) (h : ∀ x∈f.labels,0<x) :
    1∉f.leaves.map Nat.succ := by
  intro v
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp v
  have hp := h i (Forest.leaf_mem_labels _ _ hi)
  omega

theorem leafWord_leaf (n : Nat) (C : Nat → Bool) (f : Forest) :
    LeafWord (n+1) C (addLeaf f) ↔ C 1=true ∧ LeafWord n (fun i=>C (i+1)) f := by
  have leaves : (addLeaf f).leaves=1::(f.leaves.map Nat.succ) := by
    simp [addLeaf,Forest.leaves,Tree.leaves,Forest.shift_leaves]
  constructor
  · intro h
    refine ⟨(h 1 (by omega) (by omega)).mp (by simp [leaves]),?_⟩
    intro i hi hn
    have e := h (i+1) (by omega) (by omega)
    rw [leaves,List.mem_cons,in_shifted_leaf] at e
    have ni : i≠0 := by omega
    simpa [ni] using e
  · rintro ⟨hc,h⟩ i hi hb
    rw [leaves]
    by_cases e : i=1
    · simp [e,hc]
    · have eq : i=(i-1)+1 := by omega
      rw [eq,List.mem_cons,in_shifted_leaf]
      have ni : i-1+1≠1 := by omega
      simp only [ni,false_or]
      exact h (i-1) (by omega) (by omega)

theorem leafWord_internal (n : Nat) (C : Nat → Bool) (f : Forest)
    (i c : Nat) (hi : i+c≤f.len) (hc : 0<c) (hf : IsCallan n f) :
    LeafWord (n+1) C (addInternal f i c) ↔ C 1=false ∧ LeafWord n (fun i=>C (i+1)) f := by
  have leaves := addInternal_leaves f i c hi hc
  have no := shifted_no_one f (labels_positive hf)
  constructor
  · intro h
    have h1 : C 1≠true := by intro e; exact no (leaves ▸ (h 1 (by omega) (by omega)).mpr e)
    refine ⟨Bool.eq_false_iff.mpr h1,?_⟩
    intro j hj hn
    have e := h (j+1) (by omega) (by omega)
    rwa [leaves,in_shifted_leaf] at e
  · rintro ⟨h1,h⟩ j hj hN
    rw [leaves]
    by_cases e : j=1
    · simp [e,h1,no]
    · have eq : j=(j-1)+1 := by omega
      rw [eq,in_shifted_leaf]
      exact h (j-1) (by omega) (by omega)

theorem target_exact (n : Nat) (C : Nat → Bool) (f : Forest) :
    f∈targetForests n C ↔ IsCallan n f ∧ LeafWord n C f := by
  induction n generalizing C f with
  | zero =>
    constructor
    · intro h
      have e : f=.nil := by simpa [targetForests] using h
      subst f
      exact ⟨history_callan .empty,fun i hi hn=>by omega⟩
    · rintro ⟨hc,_⟩
      rw [callan_zero_nil hc]
      simp [targetForests]
  | succ n ih =>
    constructor
    · intro h
      refine ⟨target_valid _ _ _ h,?_⟩
      by_cases hc : C 1=true
      · simp only [targetForests,hc,ite_true] at h
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact (leafWord_leaf n C a).mpr ⟨hc,((ih _ a).mp ha).2⟩
      · simp only [targetForests,hc] at h
        obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp h
        obtain ⟨b,j,hj,hb,rfl⟩ := (mem_concreteInterior a f).mp hw
        obtain ⟨v,lw⟩ := (ih _ a).mp ha
        exact (leafWord_internal n C a (b-1-j) (a.len-b+1) (by omega) (by omega) v).mpr
          ⟨Bool.eq_false_iff.mpr hc,lw⟩
    · rintro ⟨valid,lw⟩
      obtain ⟨L,V,R,rfl⟩ := Forest.split_root f 1 (callan_smallest_is_root_child valid (by omega))
      have hv := contract_callan L V R valid
      cases V with
      | nil =>
        have hl := leaf_one_first L R valid
        subst L
        have eq := contract_rebuild_leaf R valid
        change LeafWord (n+1) C (.cons (.node 1 .nil) R) at lw
        rw [←eq] at lw ⊢
        have q := (leafWord_leaf n C (contract .nil .nil R)).mp lw
        simp only [targetForests,q.1,ite_true]
        exact List.mem_map.mpr ⟨_, (ih _ _).mpr ⟨hv,q.2⟩,rfl⟩
      | cons a V =>
        let W := Forest.cons a V
        let Q := contract L W R
        have good : L.len+W.len≤Q.len := by rw [contract_len]; omega
        have pos : 0<W.len := by simp [W,Forest.len]
        have eq := contract_rebuild_internal L W R valid
        rw [←eq] at lw ⊢
        have q := (leafWord_internal n C Q L.len W.len good pos hv).mp lw
        have no : C 1≠true := by rw [q.1]; decide
        simp only [targetForests,no]
        refine List.mem_flatMap.mpr ⟨Q,(ih _ _).mpr ⟨hv,q.2⟩,?_⟩
        apply (mem_concreteInterior _ _).mpr
        let b:=Q.len-W.len+1
        let j:=R.len
        have len : Q.len=L.len+W.len+R.len := contract_len L W R
        have hb : b≤Q.len := by dsimp [b]; omega
        have hj : j<b := by dsimp [j,b]; omega
        refine ⟨b,j,hj,hb,?_⟩
        unfold wrappedForest
        have e1 : b-1-j=L.len := by dsimp [b,j]; omega
        have e2 : Q.len-b+1=W.len := by dsimp [b]; omega
        rw [e1,e2]

end PoweredCatalan.SwitchWords
