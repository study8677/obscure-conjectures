import ThetaLeftInverse

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.InversionGrowth

theorem history_mem_enumerate {n k : Nat} (t : History n k) :
    History.forest t ∈ callanEnumerate n := by
  induction t with
  | empty => simp [History.forest,callanEnumerate]
  | leaf p ih =>
    apply List.mem_flatMap.mpr
    exact ⟨_,ih,by simp [History.forest,growAll]⟩
  | @wrap n k p a b hab hb ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,?_⟩
    rw [growAll,List.mem_cons]
    right
    refine List.mem_flatMap.mpr ⟨k-b,?_,?_⟩
    · rw [List.mem_range,history_forest_degree p]
      omega
    · apply List.mem_map.mpr
      refine ⟨b-1-a,?_,rfl⟩
      rw [List.mem_range,history_forest_degree p]
      omega

theorem callan_mem_iff (n : Nat) (f : Forest) :
    f∈callanEnumerate n ↔ IsCallan n f := by
  constructor
  · intro h
    induction n generalizing f with
    | zero =>
      have hf : f=.nil := by simpa [callanEnumerate] using h
      subst f
      exact history_callan .empty
    | succ n ih =>
      obtain ⟨v,hv,hf⟩ := List.mem_flatMap.mp h
      have valid := ih v hv
      rw [growAll,List.mem_cons] at hf
      rcases hf with e | h
      · subst f; exact addLeaf_callan v valid
      · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp h
        obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
        subst f
        have hb := List.mem_range.mp hi
        have hc := List.mem_range.mp hj
        exact addInternal_callan v valid _ _ (by omega) (by omega)
  · intro h
    obtain ⟨t,e⟩ := forest_complete n f h
    rw [← e]
    exact history_mem_enumerate t

open Classical in
noncomputable def uniqueList {A : Type} : List A → List A
  | [] => []
  | a::t =>
    let u := uniqueList t
    if a∈u then u else a::u

theorem mem_uniqueList {A : Type} (a : A) (l : List A) :
    a∈uniqueList l ↔ a∈l := by
  classical
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    simp only [uniqueList]
    by_cases h : x∈uniqueList t
    · rw [ite_eq_left h,ih a,List.mem_cons]
      have hx := (ih x).mp h
      constructor
      · exact Or.inr
      · rintro (rfl|hh) <;> assumption
    · rw [ite_eq_right h,List.mem_cons,List.mem_cons,ih a]

theorem nodup_uniqueList {A : Type} (l : List A) : (uniqueList l).Nodup := by
  classical
  induction l with
  | nil => simp [uniqueList]
  | cons a t ih =>
    simp only [uniqueList]
    by_cases h : a∈uniqueList t
    · simpa [h] using ih
    · simpa [h,List.nodup_cons] using ih

theorem nodup_map_on {A B : Type} (g : A → B) (l : List A)
    (nd : l.Nodup) (inj : ∀ x∈l, ∀ y∈l, g x=g y → x=y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro mesh
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mesh
      have same := inj x (by simp [hx]) a (by simp) eq
      subst x
      exact ha hx
    · exact ih ht (fun x hx y hy eq => inj x (by simp [hx]) y (by simp [hy]) eq)

theorem theta_injective_valid (n : Nat) (f g : Forest)
    (hf : IsCallan n f) (hg : IsCallan n g) (e : theta n f=theta n g) : f=g := by
  have h := congrArg (phi n) e
  rwa [phi_theta n f hf,phi_theta n g hg] at h

theorem theta_surjective_valid (n : Nat) (f : Forest) (hf : IsCallan n f) :
    ∃ g, IsCallan n g ∧ theta n g=f := by
  classical
  let l := uniqueList (callanEnumerate n)
  have valid (a : Forest) : a∈l ↔ IsCallan n a :=
    (mem_uniqueList a _).trans (callan_mem_iff n a)
  have nd : l.Nodup := nodup_uniqueList _
  let images := l.map (theta n)
  have nImages : images.Nodup :=
    nodup_map_on _ _ nd (fun x hx y hy eq =>
      theta_injective_valid n x y ((valid x).mp hx) ((valid y).mp hy) eq)
  have allImage : ∀ x∈images, x∈l := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (valid _).mpr (theta_structure n a ((valid a).mp ha)).1
  by_cases hm : f∈images
  · obtain ⟨g,hg,e⟩ := List.mem_map.mp hm
    exact ⟨g,(valid g).mp hg,e⟩
  · have hnd : (f::images).Nodup := List.nodup_cons.mpr ⟨hm,nImages⟩
    have hSub : f::images ⊆ l := by
      intro a ha
      rcases List.mem_cons.mp ha with e | ha
      · exact (valid a).mpr (e.symm ▸ hf)
      · exact allImage a ha
    have hl := hnd.length_le_of_subset hSub
    simp [images] at hl
    omega

theorem theta_phi (n : Nat) (f : Forest) (h : IsCallan n f) :
    theta n (phi n f)=f := by
  obtain ⟨g,hg,rfl⟩ := theta_surjective_valid n f h
  rw [phi_theta n g hg]

theorem phi_valid (n : Nat) (f : Forest) (h : IsCallan n f) : IsCallan n (phi n f) := by
  obtain ⟨g,hg,rfl⟩ := theta_surjective_valid n f h
  rwa [phi_theta n g hg]

end PoweredCatalan.CallanGrowth
