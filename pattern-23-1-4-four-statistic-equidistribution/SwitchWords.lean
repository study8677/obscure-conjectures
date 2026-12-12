import PsiSurjection

namespace PoweredCatalan.SwitchWords

/-- A monomial of the switching transfer. Multiplicity is represented by the
number of copies in a list; no coefficient cancellation is used. -/
structure State where
  degree : Nat
  points : Nat
  marks : List Nat
  deriving DecidableEq, Repr

def leaf (s : State) : State := ⟨s.degree+1,s.points,s.marks⟩

/-- b is the new root degree, and a is the reversed, zero-based start
index among its b possible placements. -/
def wrap (tag : Option Nat) (s : State) (b a : Nat) : State :=
  ⟨b,s.points+(if b<s.degree ∨ a+1=s.degree then 1 else 0),
   if b=s.degree ∧ a+1=s.degree then tag.toList++s.marks else s.marks⟩

def interior (tag : Option Nat) (s : State) : List State :=
  (List.range s.degree).flatMap fun j =>
    (List.range (j+1)).map fun a => wrap tag s (j+1) a

def pivot (s : State) : List State :=
  (List.range (s.degree+1)).map fun j => wrap none (leaf s) (j+1) 0

theorem wrap_leaf_reindex (s : State) (b a : Nat) :
    wrap none (leaf s) (b+1) (a+1) = leaf (wrap none s b a) := by
  simp [wrap,leaf]

theorem flatMap_distribute {A B : Type} (xs : List A) (f g : A → List B) :
    (xs.flatMap fun a => f a++g a).Perm (xs.flatMap f++xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have h := ih.append_left (f x++g x)
    have r := (List.perm_append_comm (l₁:=g x) (l₂:=xs.flatMap f)).append_right (xs.flatMap g)
    have t := r.append_left (f x)
    exact h.trans (by simpa only [List.append_assoc] using t)

theorem interior_leaf (s : State) :
    (interior none (leaf s)).Perm ((interior none s).map leaf++pivot s) := by
  let first := fun j => [wrap none (leaf s) (j+1+1) 0]
  let second := fun j => (List.range (j+1)).map (fun a=>leaf (wrap none s (j+1) a))
  have inner (j : Nat) :
      ((List.range (j+1+1)).map fun a=>wrap none (leaf s) (j+1+1) a) =
        first j ++ second j := by
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [first,second,List.singleton_append]
    congr 1
    apply List.map_congr_left
    intro a _
    exact wrap_leaf_reindex s (j+1) a
  have expand : interior none (leaf s)=
      wrap none (leaf s) 1 0 :: ((List.range s.degree).flatMap fun j=>first j++second j) := by
    change ((List.range (s.degree+1)).flatMap fun j =>
      (List.range (j+1)).map (fun a=>wrap none (leaf s) (j+1) a))=_
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change wrap none (leaf s) 1 0 :: ((List.range s.degree).flatMap
      fun j => (List.range (j+1+1)).map (fun a=>wrap none (leaf s) (j+1+1) a)) = _
    exact congrArg (List.cons (wrap none (leaf s) 1 0))
      (congrArg (fun f : Nat → List State => (List.range s.degree).flatMap f) (funext inner))
  have mapLeaf : ((List.range s.degree).flatMap second)=(interior none s).map leaf := by
    simp [interior,List.map_flatMap,List.map_map,second,Function.comp_def]
  have firstPivot :
      (wrap none (leaf s) 1 0 :: (List.range s.degree).flatMap first)=pivot s := by
    rw [pivot,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    induction List.range s.degree with
    | nil => rfl
    | cons x xs ih => simp [first,ih,Function.comp_apply]
  rw [expand]
  have h := (flatMap_distribute (List.range s.degree) first second).cons
    (wrap none (leaf s) 1 0)
  rw [←List.cons_append,firstPivot,mapLeaf] at h
  exact h.trans List.perm_append_comm

end PoweredCatalan.SwitchWords
