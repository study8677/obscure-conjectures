import ThetaCaseThree

namespace PoweredCatalan.CallanGrowth

mutual
  theorem Tree.unshift_shift (t : Tree) :
      (t.shift.relabel (fun x => x-1))=t := by
    cases t with
    | node x f =>
      simp [Tree.shift,Tree.relabel,Forest.unshift_shift f]
  theorem Forest.unshift_shift (f : Forest) :
      (f.shift.relabel (fun x => x-1))=f := by
    cases f with
    | nil => rfl
    | cons a t => simp [Forest.shift,Forest.relabel,Tree.unshift_shift a,Forest.unshift_shift t]
end

def recoverForest (f : Forest) : Option Forest :=
  (f.splitLabel 1).map fun (L,C,R) => contract L C R

theorem recover_addLeaf (f : Forest) : recoverForest (addLeaf f)=some f := by
  simp [recoverForest,addLeaf,Forest.splitLabel,contract,Forest.app,Forest.relabel,Forest.unshift_shift]

theorem addInternal_split_one (f : Forest) (i c : Nat)
    (pos : ∀ a∈f.labels,0<a) :
    (addInternal f i c).splitLabel 1 =
      some (f.shift.take i,(f.shift.drop i).take c,(f.shift.drop i).drop c) := by
  let L:=f.shift.take i
  have no : 1∉L.roots := by
    intro h
    have hl := Forest.roots_subset_labels L 1 h
    have hv : 1∈f.shift.labels := by
      rw [← Forest.take_drop i f.shift,Forest.labels_app]
      exact List.mem_append.mpr (Or.inl hl)
    rw [Forest.shift_labels] at hv
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hv
    have hpos := pos x hx
    omega
  unfold addInternal
  exact splitLabel_append_at _ _ _ _ no

theorem recover_addInternal (f : Forest) (i c : Nat)
    (pos : ∀ a∈f.labels,0<a) :
    recoverForest (addInternal f i c)=some f := by
  rw [recoverForest,addInternal_split_one f i c pos]
  simp only [Option.map_some,contract]
  rw [Forest.take_drop,Forest.take_drop,Forest.unshift_shift]

def recoverStamp (f : Forest) : Option (Nat × Nat) :=
  match f.splitLabel 1 with
  | some (_, .cons _ _, R) => some (R.len, f.len)
  | _ => none

theorem stamp_addLeaf (f : Forest) : recoverStamp (addLeaf f)=none := rfl

theorem stamp_addInternal (f : Forest) (i c : Nat)
    (hc : 0<c) (h : i+c≤f.len) (pos : ∀ a∈f.labels,0<a) :
    recoverStamp (addInternal f i c)=some (f.len-(i+c), f.len-c+1) := by
  rw [recoverStamp,addInternal_split_one f i c pos]
  cases he : (f.shift.drop i).take c with
  | nil =>
    have h1 : ((f.shift.drop i).take c).len = c := by
      have h2 : c≤f.len-i := by omega
      simp [Nat.min_eq_left h2]
    rw [he,Forest.len] at h1
    omega
  | cons a C =>
    rw [addInternal_len _ _ _ h]
    simp
    omega

open PoweredCatalan.InversionGrowth

def traceForest : Nat → Forest → List (Option (Nat × Nat))
  | 0,_ => []
  | n+1,f =>
    match recoverForest f with
    | none => []
    | some old => recoverStamp f :: traceForest n old

theorem trace_history {n k : Nat} (t : History n k) :
    traceForest n (History.forest t) = t.word := by
  induction t with
  | empty => rfl
  | leaf p ih =>
    simp [traceForest,History.forest,History.word,recover_addLeaf,stamp_addLeaf,ih]
  | @wrap n k p a b hab hb ih =>
    have pos : ∀ x∈(History.forest p).labels,0<x := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((history_labels p).mem_iff.mp hx)
      omega
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by
      rw [history_forest_degree p]; omega
    have hc : 0<k-b+1 := by omega
    have ha : k-(b-1-a+(k-b+1))=a := by omega
    have hB : k-(k-b+1)+1=b := by omega
    simp [traceForest,History.forest,History.word,recover_addInternal _ _ _ pos,
      stamp_addInternal _ _ _ hc hv pos,ih,history_forest_degree p,ha,hB]

theorem forest_word_unique {n k d : Nat} (t : History n k) (u : History n d)
    (h : History.forest t=History.forest u) : t.word=u.word := by
  rw [← trace_history t,← trace_history u,h]

end PoweredCatalan.CallanGrowth
