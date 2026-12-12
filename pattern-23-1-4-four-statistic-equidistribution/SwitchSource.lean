import SwitchTargetUnique

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

/-- Before the pivot, append the distinguished largest leaf to the
ordinary forest with which the target replay agrees. -/
def distinguished (size : Nat) (f : Forest) : Forest :=
  f.app (.cons (.node (size+1) .nil) .nil)

theorem distinguished_labels_positive (size : Nat) (f : Forest)
    (pos : ∀ x∈f.labels,0<x) :
    ∀ x ∈ (distinguished size f).labels,0<x := by
  intro x h
  simp only [distinguished,Forest.labels_app,Forest.labels,Tree.labels,List.append_nil] at h
  rcases List.mem_append.mp h with he|he
  · exact pos x he
  · simp only [List.mem_singleton] at he
    omega

theorem distinguished_unary (size : Nat) (f : Forest) :
    (distinguished size f).unaryFirst=f.unaryFirst := by
  cases f with
  | nil => rfl
  | cons a r => rfl

theorem distinguished_score (size : Nat) (f : Forest) :
    (distinguished size f).score none=f.score none := by
  rw [distinguished,Forest.score_app]
  simp [Forest.score,Tree.score,markHead,Forest.len]

theorem distinguished_state (size p cutoff : Nat) (f : Forest) :
    readState p cutoff (distinguished size f)=leaf (readState p cutoff f) := by
  simp only [readState,leaf,lowMarks,distinguished_score,distinguished_unary]
  simp [distinguished,Forest.len]

/-- The actual pivot wraps a nonempty group containing the distinguished
rightmost child. In reverse index coordinates this is the a=0 branch. -/
def concretePivot (size : Nat) (f : Forest) : List Forest :=
  (List.range (f.len+1)).map fun j => wrappedForest (distinguished size f) (j+1) 0

theorem read_concrete_pivot (size p cutoff : Nat) (f : Forest)
    (hp : 0<p) (large : cutoff≤p) (pos : ∀ x∈f.labels,0<x) :
    (concretePivot size f).map (readState (p-1) cutoff)=
      pivot (readState p cutoff f) := by
  unfold concretePivot pivot
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  change readState (p-1) cutoff (wrappedForest (distinguished size f) (j+1) 0)
    = wrap none (leaf (readState p cutoff f)) (j+1) 0
  have le : j+1 ≤ (distinguished size f).len := by
    simp [distinguished,Forest.len]; omega
  rw [wrapped_read p cutoff _ _ _ hp (by omega) le (distinguished_labels_positive size f pos),
      distinguished_state]
  have nn : ¬ p<cutoff := by omega
  simp [labelMark,nn]

theorem distinguished_valid (n : Nat) (f : Forest) (h : IsCallan n f) :
    IsCallan (n+1) (distinguished n f) := by
  refine ⟨?_,Forest.app_increases _ _ h.2.1 ?_,?_⟩
  · simp only [distinguished,Forest.labels_app,Forest.labels,Tree.labels,List.append_nil]
    rw [List.range_succ,List.map_append]
    exact h.1.append (List.Perm.refl [n+1])
  · simp [Forest.increases,Tree.increases,Forest.labels]
  · simp only [distinguished,Forest.leaves_app,Forest.leaves,Tree.leaves,List.append_nil]
    refine List.pairwise_append.mpr ⟨h.2.2,by simp,?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp (Forest.leaf_mem_labels _ _ hx))
    have b := List.mem_range.mp hj
    omega

def sourceForests : Nat → (Nat → Bool) → List Forest
  | 0,_ => []
  | n+1,C =>
    let prev := sourceForests n (fun i=>C (i+1))
    if C 1 then prev.map addLeaf ++ (targetForests n (fun i=>C (i+1))).flatMap (concretePivot n)
    else prev.flatMap concreteInterior

theorem source_valid (n : Nat) (C : Nat → Bool) (f : Forest)
    (mem : f∈sourceForests n C) : IsCallan (n+1) f := by
  induction n generalizing C f with
  | zero => simp [sourceForests] at mem
  | succ n ih =>
    by_cases hc : C 1=true
    · simp only [sourceForests,hc,ite_true,List.mem_append] at mem
      rcases mem with h|h
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact addLeaf_callan _ (ih _ _ hp)
      · obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp h
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
        have k := List.mem_range.mp hj
        have hv := distinguished_valid n p (target_valid n _ _ hp)
        have eq : (distinguished n p).len=p.len+1 := by simp [distinguished,Forest.len]
        exact addInternal_callan _ hv _ _ (by rw [eq]; omega) (by rw [eq]; omega)
    · simp only [sourceForests,hc] at mem
      obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,a,hA,hB,rfl⟩ := (mem_concreteInterior p f).mp hh
      exact addInternal_callan _ (ih _ _ hp) _ _ (by omega) (by omega)

theorem source_read (n : Nat) (C : Nat → Bool) (offset cutoff : Nat)
    (hCut : ∀ i, 0<i → i≤n → C i=true → cutoff≤offset+i) :
    (sourceForests n C).map (readState offset cutoff)=
      (replay (targetEvents n C offset cutoff) [base] []).2 := by
  induction n generalizing C offset with
  | zero => rfl
  | succ n ih =>
    let C' := fun i=>C (i+1)
    have hB : ∀ i, 0<i → i≤n → C' i=true → cutoff≤offset+1+i := by
      intro i hi hn e
      have hh := hCut (i+1) (by omega) (by omega) e
      omega
    have sy := ih C' (offset+1) hB
    have tx := target_read n C' (offset+1) cutoff hB
    rw [targetEvents,replay_append]
    by_cases hc : C 1=true
    · have large : cutoff≤offset+1 := hCut 1 (by omega) (by omega) hc
      simp only [sourceForests,hc,ite_true,replay,List.foldl_cons,List.foldl_nil,eventUpdate,List.map_append]
      change ((sourceForests n C').map addLeaf).map (readState offset cutoff) ++
        ((targetForests n C').flatMap (concretePivot n)).map (readState offset cutoff) =
        ((replay (targetEvents n C' (offset+1) cutoff) [base] []).2).map leaf ++
          pivots (replay (targetEvents n C' (offset+1) cutoff) [base] []).1
      rw [←sy,←tx,List.map_map,List.map_map,List.map_flatMap,pivots,List.flatMap_map]
      congr 1
      · apply List.map_congr_left
        intro f hf
        exact leaf_read _ _ f large (labels_positive (source_valid n _ _ hf))
      · apply flatMap_congr_mem
        intro f hf
        exact read_concrete_pivot n _ _ f (by omega) large (labels_positive (target_valid n _ _ hf))
    · simp only [sourceForests,hc,replay,List.foldl_cons,List.foldl_nil,eventUpdate]
      change ((sourceForests n C').flatMap concreteInterior).map (readState offset cutoff) =
        sweep (labelMark (offset+1) cutoff) (replay (targetEvents n C' (offset+1) cutoff) [base] []).2
      rw [←sy,sweep,List.map_flatMap,List.flatMap_map]
      apply flatMap_congr_mem
      intro f hf
      exact read_concreteInterior (offset+1) cutoff f (by omega) (labels_positive (source_valid n _ _ hf))

/-- Exact multiset equality for the concrete target and pivoted-source
forest recurrences, not merely for evaluations of their polynomials. The
separate source classification by theta-transformed leaf sets is needed
to tie sourceForests to the original leaf fiber. -/
theorem concrete_switch_without_one (n cutoff : Nat) (C : Nat→Bool)
    (no : C 1=false) (hc : 1<cutoff)
    (bound : ∀ i, 0<i → i≤n+1 → C i=true → cutoff≤i) :
    (((targetForests (n+1) C).map (readState 0 cutoff)).map output).Perm
      (((sourceForests n (fun i=>C (i+1))).map (readState 1 cutoff)).map outputRoot) := by
  rw [source_read n (fun i=>C (i+1)) 1 cutoff
    (fun i hi hn e=>by simpa only [Nat.add_comm] using bound (i+1) (by omega) (by omega) e)]
  exact target_finish_read n C cutoff no hc bound

end PoweredCatalan.SwitchWords
