import TreeRecovery

namespace PoweredCatalan.CallanGrowth

open PoweredCatalan.InversionGrowth

def TopRoot (n : Nat) (f : Forest) : Prop :=
  ∃ L : Forest, f=L.app (.cons (.node n .nil) .nil)

def FirstOne (f : Forest) : Prop :=
  ∃ R : Forest, f=.cons (.node 1 .nil) R

theorem labels_positive {n : Nat} {f : Forest} (h : IsCallan n f) :
    ∀ x∈f.labels,0<x := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
  omega

theorem remove_top_leaf {n : Nat} (L : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node (n+1) .nil) .nil))) : IsCallan n L := by
  refine ⟨?_,(Forest.increases_app_iff _ _).mp h.2.1 |>.1,?_⟩
  · have h1 := h.1
    rw [List.range_succ,List.map_append] at h1
    simp only [Forest.labels_app,Forest.labels,Tree.labels,List.append_nil,List.map_cons,List.map_nil] at h1
    have l := List.perm_append_comm (l₁ := [n+1]) (l₂ := L.labels)
    have r := List.perm_append_comm (l₁ := (List.range n).map Nat.succ) (l₂ := [n+1])
    exact (l.trans (h1.trans r)).cons_inv
  · exact (List.pairwise_append.mp (by simpa only [Forest.leaves_app,Forest.leaves,Tree.leaves,List.append_nil] using h.2.2 :
      List.Pairwise (·<·) (L.leaves++[n+1]))).1

theorem addLeaf_callan {n : Nat} (f : Forest) (h : IsCallan n f) :
    IsCallan (n+1) (addLeaf f) := by
  obtain ⟨t,ht⟩ := forest_complete n f h
  have hw := history_callan (History.leaf t)
  simpa only [History.forest,ht] using hw

theorem addInternal_callan {n : Nat} (f : Forest) (h : IsCallan n f) (i c : Nat)
    (hi : i+c≤f.len) (hc : 0<c) : IsCallan (n+1) (addInternal f i c) := by
  obtain ⟨t,ht⟩ := forest_complete n f h
  let b:=f.len-c+1
  let a:=f.len-(i+c)
  have hp : a<b := by dsimp [a,b]; omega
  have hb : b≤f.len := by dsimp [b]; omega
  have hi' : b-1-a=i := by dsimp [a,b]; omega
  have hc' : f.len-b+1=c := by dsimp [b]; omega
  simpa only [History.forest,ht,hi',hc'] using history_callan (History.wrap t a b hp hb)

theorem popLast_exists (f : Forest) (h : f≠.nil) :
    ∃ L x, f.popLast=some (L,x) := by
  cases f with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => exact ⟨.nil,a,rfl⟩
    | cons b t =>
      obtain ⟨L,x,he⟩ := popLast_exists (.cons b t) (by intro h; cases h)
      exact ⟨.cons a L,x,by simp [Forest.popLast,he]⟩
termination_by structural f

theorem theta_other (n : Nat) (f : Forest) (h : ¬TopRoot (n+1) f) :
    theta (n+1) f=thetaBody (theta n) f := by
  cases he : f.popLast with
  | none => simp [theta,he]
  | some v =>
    rcases v with ⟨L,⟨x,C⟩⟩
    cases C with
    | nil =>
      have hh : x≠n+1 := by intro e; subst x; exact h ⟨L,popLast_sound f L _ he⟩
      simp [theta,he,hh]
    | cons a C => simp [theta,he]

theorem firstOne_of_small_leaf {n : Nat} {f : Forest} (h : IsCallan (n+1) f)
    (hh : 1∈f.leaves) : FirstOne f := by
  obtain ⟨L,C,R,rfl⟩ := Forest.split_root f 1 (callan_smallest_is_root_child h (by omega))
  cases C with
  | nil =>
    have e := leaf_one_first L R h
    subst L; exact ⟨R,rfl⟩
  | cons a C =>
    have ht : 1∈(L.app ((Forest.cons a C).app R)).leaves := by
      simpa [Forest.leaves,Tree.leaves,List.append_assoc] using hh
    have hbad := contract_raw_min L (.cons a C) R h 1 (Forest.leaf_mem_labels _ _ ht)
    omega

theorem firstOne_iff_small_leaf {n : Nat} {f : Forest} (h : IsCallan (n+1) f) :
    FirstOne f ↔ 1∈f.leaves := by
  constructor
  · rintro ⟨R,rfl⟩; simp [Forest.leaves,Tree.leaves]
  · exact firstOne_of_small_leaf h

@[simp] theorem Forest.shift_app (a b : Forest) : (a.app b).shift=a.shift.app b.shift := by
  cases a with
  | nil => rfl
  | cons x t => simp [Forest.app,Forest.shift,Forest.shift_app t b]
termination_by structural a

theorem prepended_top_forward (n : Nat) (R : Forest)
    (valid : IsCallan (n+1) (.cons (.node 1 .nil) R)) :
    TopRoot n (contract .nil .nil R) → TopRoot (n+1) (.cons (.node 1 .nil) R) := by
  rintro ⟨L,h⟩
  have pos : ∀ x∈R.labels,0<x := by
    intro x hx
    exact labels_positive valid x (by simp [Forest.labels,Tree.labels,hx])
  have he : (contract .nil .nil R).shift=R :=
    Forest.shift_unshift R pos
  have hr : R=L.shift.app (.cons (.node (n+1) .nil) .nil) := by
    rw [h] at he
    simpa [Forest.shift,Tree.shift] using he.symm
  exact ⟨.cons (.node 1 .nil) L.shift,by rw [hr]; rfl⟩

end PoweredCatalan.CallanGrowth
