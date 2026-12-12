import SwitchWords
namespace PoweredCatalan.SwitchWords

theorem flatMap_congr_mem {A B : Type} {l : List A} {f g : A → List B}
    (h : ∀ a∈l, f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun a ha=>h a (by simp [ha]))]

def bump (tag : Option Nat) (s : State) : State :=
  ⟨s.degree,s.points+1,tag.toList++s.marks⟩

def ordinary (s : State) : List State :=
  ((List.range (s.degree-1)).flatMap fun j =>
    (List.range (j+1)).map fun a => wrap none s (j+1) a) ++
    ((List.range (s.degree-1)).map fun a=>wrap none s s.degree a)

def diagonal (tag : Option Nat) (s : State) : List State :=
  if s.degree=0 then [] else [bump tag s]

theorem wrap_tag_irrelevant (tag : Option Nat) (s : State) (b a : Nat)
    (no : ¬(b=s.degree ∧ a+1=s.degree)) :
    wrap tag s b a=wrap none s b a := by simp [wrap,no]

theorem wrap_diagonal (tag : Option Nat) (s : State) (b a : Nat)
    (hb : b=s.degree) (ha : a+1=s.degree) :
    wrap tag s b a=bump tag s := by simp [wrap,bump,hb,ha]

theorem interior_split (tag : Option Nat) (s : State) :
    interior tag s = ordinary s++diagonal tag s := by
  cases hs : s.degree with
  | zero => simp [interior,ordinary,diagonal,hs]
  | succ k =>
    unfold interior ordinary diagonal
    simp only [hs,Nat.add_one_sub_one,Nat.succ_ne_zero,ite_false]
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have he : ((List.range k).flatMap fun j => (List.range (j+1)).map fun a=>wrap tag s (j+1) a) =
        ((List.range k).flatMap fun j => (List.range (j+1)).map fun a=>wrap none s (j+1) a) := by
      apply flatMap_congr_mem
      intro j hj
      apply List.map_congr_left
      intro a _
      have h1 := List.mem_range.mp hj
      exact wrap_tag_irrelevant tag s _ _ (by rw [hs]; omega)
    rw [he,List.range_succ (n:=k),List.map_append]
    have ht : ((List.range k).map fun a=>wrap tag s (k+1) a)=
        (List.range k).map (fun a=>wrap none s (k+1) a) := by
      apply List.map_congr_left
      intro a ha
      have h1 := List.mem_range.mp ha
      exact wrap_tag_irrelevant tag s _ _ (by rw [hs]; omega)
    rw [ht]
    simp only [List.map_cons,List.map_nil]
    rw [wrap_diagonal tag s (k+1) k hs.symm (by omega),List.append_assoc]

theorem wrap_bump (tag : Option Nat) (s : State) (b a : Nat) :
    wrap none (bump tag s) b a=bump tag (wrap none s b a) := by
  by_cases h : b=s.degree ∧ a+1=s.degree <;> simp [wrap,bump,Nat.add_left_comm,Nat.add_comm,h]
    <;> rfl

theorem ordinary_bump (tag : Option Nat) (s : State) :
    ordinary (bump tag s)=(ordinary s).map (bump tag) := by
  unfold ordinary
  have deg : (bump tag s).degree=s.degree := rfl
  simp only [List.map_append,List.map_flatMap,List.map_map,deg]
  have hh (b a : Nat) : wrap none (bump tag s) b a=bump tag (wrap none s b a) :=
    wrap_bump tag s b a
  simpa [Function.comp_def] using congrArg (fun f : Nat → Nat → State =>
    ((List.range (s.degree-1)).flatMap fun j => (List.range (j+1)).map (f (j+1))) ++
      ((List.range (s.degree-1)).map (f s.degree))) (funext (fun b => funext (hh b)))

theorem ordinary_positive (s t : State) (h : t∈ordinary s) :
    0<t.degree := by
  unfold ordinary at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simp [wrap]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have h1 := List.mem_range.mp ha
    simp [wrap]
    omega

theorem flatMap_single {A B : Type} (f : A → B) (l : List A) :
    (l.flatMap fun x=>[f x])=l.map f := by
  induction l <;> simp_all

theorem ordinary_diagonal (s : State) (tag : Option Nat) :
    ((ordinary s).flatMap (diagonal tag))=((ordinary s).map (bump tag)) := by
  rw [←flatMap_single]
  apply flatMap_congr_mem
  intro t ht
  have nz : t.degree≠0 := by have h := ordinary_positive s t ht; omega
  simp [diagonal,nz]

theorem bump_none_commute (tag : Option Nat) (s : State) :
    bump none (bump tag s)=bump tag (bump none s) := rfl

theorem interior_commute (tag : Option Nat) (s : State) :
    ((interior tag s).flatMap (interior none)).Perm
      ((interior none s).flatMap (interior tag)) := by
  by_cases h : s.degree=0
  · simp [interior,h]
  have expand (u v : Option Nat) :
      ((interior u s).flatMap (interior v)).Perm
        (((ordinary s).flatMap ordinary) ++
          ((ordinary s).map (bump v)) ++
          ((ordinary s).map (bump u)) ++ [bump v (bump u s)]) := by
    rw [interior_split u s,diagonal,ite_eq_right h,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,interior_split,
      ordinary_bump]
    have h2 : (bump u s).degree≠0 := h
    rw [diagonal,ite_eq_right h2]
    have hp : ((ordinary s).flatMap (interior v)) =
        ((ordinary s).flatMap (fun a=>ordinary a++diagonal v a)) := by
      apply flatMap_congr_mem
      intro a _
      exact interior_split v a
    rw [hp]
    have he := flatMap_distribute (ordinary s) ordinary (diagonal v)
    rw [ordinary_diagonal] at he
    simpa only [List.append_assoc] using
      (he.append_right ((ordinary s).map (bump u)++[bump v (bump u s)]))
  have sw := List.perm_append_comm
    (l₁:=(ordinary s).map (bump none)) (l₂:=(ordinary s).map (bump tag))
  have hswap := sw.append_left ((ordinary s).flatMap ordinary)
  have hm := hswap.append_right [bump none (bump tag s)]
  have eq := bump_none_commute tag s
  apply (expand tag none).trans
  apply List.Perm.trans _ (expand none tag).symm
  simpa only [List.append_assoc,eq] using hm

end PoweredCatalan.SwitchWords
