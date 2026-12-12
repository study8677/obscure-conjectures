import ThetaScoreGlobal

namespace PoweredCatalan.CallanGrowth

def parentPlus (f : Forest) : Nat := f.rpath.getLast?.getD 0 + 1

mutual
  theorem Tree.rpath_relabel (g : Nat → Nat) (t : Tree) :
      (t.relabel g).rpath=t.rpath.map g := by
    cases t with
    | node x C =>
      cases C with
      | nil => rfl
      | cons a t =>
        have h := Forest.rpath_relabel g (.cons a t)
        exact congrArg (List.cons (g x)) h
  theorem Forest.rpath_relabel (g : Nat → Nat) (f : Forest) :
      (f.relabel g).rpath=f.rpath.map g := by
    cases f with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => exact Tree.rpath_relabel g a
      | cons b t => exact Forest.rpath_relabel g (.cons b t)
end

mutual
  theorem Tree.rpath_mem_labels (t : Tree) (x : Nat) (h : x∈t.rpath) : x∈t.labels := by
    cases t with
    | node y C =>
      cases C with
      | nil => simp [Tree.rpath] at h
      | cons a t =>
        rcases List.mem_cons.mp h with he|ht
        · simp [he,Tree.labels]
        · exact List.mem_cons_of_mem _ (Forest.rpath_mem_labels (.cons a t) x ht)
  theorem Forest.rpath_mem_labels (f : Forest) (x : Nat) (h : x∈f.rpath) : x∈f.labels := by
    cases f with
    | nil => simp [Forest.rpath] at h
    | cons a t =>
      cases t with
      | nil => simpa [Forest.labels] using Tree.rpath_mem_labels a x h
      | cons b t =>
        have hh := Forest.rpath_mem_labels (.cons b t) x h
        exact List.mem_append.mpr (Or.inr hh)
end

theorem rpath_node_nonempty (x : Nat) (C : Forest) (h : C≠.nil) :
    (Tree.node x C).rpath=x::C.rpath := by cases C <;> simp_all [Tree.rpath]

theorem rpath_nonempty_of_notTop {n : Nat} {f : Forest}
    (h : IsCallan (n+1) f) (hTop : ¬TopRoot (n+1) f) : f.rpath≠[] := by
  intro em
  have nf : f≠.nil := by
    intro e
    rw [e] at h
    have hg := callan_largest_is_leaf h (by omega)
    simp [Forest.leaves] at hg
  obtain ⟨L,a,hp⟩ := popLast_exists f nf
  have eq := popLast_sound f L a hp
  rw [eq,Forest.rpath_app_nonempty L _ (by intro h; cases h)] at em
  change a.rpath=[] at em
  cases a with
  | node x C =>
    cases C with
    | cons b t => simp [Tree.rpath] at em
    | nil =>
      have leafMax := callan_largest_is_leaf h (by omega)
      rw [eq] at leafMax
      simp only [Forest.leaves_app,Forest.leaves,Tree.leaves,List.append_nil,
        List.mem_append,List.mem_singleton] at leafMax
      rcases leafMax with hm|hm
      · have ord := h.2.2
        rw [eq] at ord
        simp only [Forest.leaves_app,Forest.leaves,Tree.leaves,List.append_nil] at ord
        have good := (List.pairwise_append.mp ord).2.2 (n+1) hm x (by simp)
        have xr : x∈f.labels := by rw [eq]; simp [Forest.labels,Tree.labels]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp xr)
        have bound := List.mem_range.mp hj
        omega
      · subst x; exact hTop ⟨L,eq⟩

theorem parent_plus_top {n : Nat} {f : Forest} (h : TopRoot n f) :
    parentPlus f=1 := by
  obtain ⟨L,rfl⟩ := h
  unfold parentPlus
  rw [Forest.rpath_app_nonempty _ _ (by intro h; cases h)]
  rfl

theorem Forest.past_parent_shift_from_path (f : Forest) (h : f.rpath≠[])
    (pos : ∀ x∈f.labels, 0<x) :
    parentPlus (f.relabel (fun x=>x-1))+1=parentPlus f := by
  unfold parentPlus
  rw [Forest.rpath_relabel,List.getLast?_map]
  cases hl : f.rpath.getLast? with
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp hl))
  | some x =>
    have hp := pos x (Forest.rpath_mem_labels f x (List.mem_of_getLast? hl))
    simp
    omega

theorem parent_contract_internal {n : Nat} (L C R : Forest)
    (hc : C≠.nil)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R)))
    (high : ¬ TopRoot (n+1) (L.app (.cons (.node 1 C) R))) :
    parentPlus (contract L C R)+1=parentPlus (L.app (.cons (.node 1 C) R)) := by
  have raw := contract_raw_min L C R h
  have path := rpath_nonempty_of_notTop h high
  by_cases hr : R=.nil
  · subst R
    have hh : (L.app (.cons (.node 1 C) .nil)).rpath=1::C.rpath := by
      rw [Forest.rpath_app_nonempty L _ (by intro h; cases h)]
      exact rpath_node_nonempty 1 C hc
    have hcontract : (contract L C .nil).rpath=C.rpath.map (fun x=>x-1) := by
      simp only [contract,Forest.rpath_relabel,Forest.app_nil_local]
      rw [Forest.rpath_app_nonempty L C hc]
    simp only [parentPlus,hcontract,hh,List.getLast?_map,List.getLast?_cons,Option.getD_some]
    cases he : C.rpath.getLast? with
    | none => rfl
    | some x =>
      have hx := Forest.rpath_mem_labels C x (List.mem_of_getLast? he)
      have hp := raw x (by simp [hx])
      simp
      omega
  · have he : (L.app (.cons (.node 1 C) R)).rpath=R.rpath := by
      rw [Forest.rpath_app_nonempty L _ (by intro h; cases h)]
      cases R with
      | nil => contradiction
      | cons a t => rfl
    have ron : R.rpath≠[] := he ▸ path
    have hore : (contract L C R).rpath=(R.relabel (fun x=>x-1)).rpath := by
      simp only [contract,Forest.rpath_relabel]
      rw [←Forest.app_assoc,Forest.rpath_app_nonempty _ _ hr]
    have hp := Forest.past_parent_shift_from_path R ron (fun x hx => by
      have hz := raw x (by simp [hx]); omega)
    simpa only [parentPlus,he,hore] using hp

theorem parent_contract_first_leaf {n : Nat} (R : Forest)
    (h : IsCallan (n+1) (.cons (.node 1 .nil) R))
    (high : ¬TopRoot (n+1) (.cons (.node 1 .nil) R)) :
    parentPlus (contract .nil .nil R)+1=parentPlus (.cons (.node 1 .nil) R) := by
  have path := rpath_nonempty_of_notTop h high
  have he : (Forest.cons (.node 1 .nil) R).rpath=R.rpath := by cases R <;> rfl
  have ron : R.rpath≠[] := he ▸ path
  simpa only [contract,Forest.app,parentPlus,he] using
    Forest.past_parent_shift_from_path R ron (fun x hx => by
      have hp := contract_raw_min .nil .nil R h x hx; omega)

end PoweredCatalan.CallanGrowth
