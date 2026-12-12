import CallanLeftMarks

namespace PoweredCatalan.CallanGrowth

def Forest.splitLabel (x : Nat) : Forest → Option (Forest × Forest × Forest)
  | .nil => none
  | .cons (.node y C) R =>
    if x=y then some (.nil,C,R)
    else (R.splitLabel x).map fun (L,C',R') => (.cons (.node y C) L,C',R')

def Forest.popLast : Forest → Option (Forest × Tree)
  | .nil => none
  | .cons a .nil => some (.nil,a)
  | .cons a (.cons b T) =>
    ((Forest.cons b T).popLast).map fun (L,x) => (.cons a L,x)

theorem splitLabel_sound (f : Forest) (x : Nat) (L C R : Forest)
    (h : f.splitLabel x=some (L,C,R)) : f=L.app (.cons (.node x C) R) := by
  cases f with
  | nil => simp [Forest.splitLabel] at h
  | cons a t =>
    cases a with
    | node y s =>
      simp only [Forest.splitLabel] at h
      by_cases e : x=y
      · subst y
        simp at h ⊢
        obtain ⟨rfl,rfl,rfl⟩ := h
        rfl
      · rw [ite_eq_right e] at h
        cases ht : t.splitLabel x with
        | none => simp [ht] at h
        | some v =>
          rcases v with ⟨A,B,C'⟩
          simp [ht] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          have h1 := splitLabel_sound t x A B C' ht
          simp [Forest.app,← h1]
termination_by structural f

theorem splitLabel_exists (f : Forest) (x : Nat) (h : x∈f.roots) :
    ∃ L C R, f.splitLabel x=some (L,C,R) := by
  cases f with
  | nil => simp [Forest.roots] at h
  | cons a t =>
    cases a with
    | node y s =>
      have hh := List.mem_cons.mp h
      rcases hh with h0|h1
      · subst y
        exact ⟨.nil,s,t,by simp [Forest.splitLabel]⟩
      · by_cases e : x=y
        · subst y
          exact ⟨.nil,s,t,by simp [Forest.splitLabel]⟩
        · obtain ⟨A,B,C,he⟩ := splitLabel_exists t x h1
          exact ⟨.cons (.node y s) A,B,C,by simp [Forest.splitLabel,e,he]⟩
termination_by structural f

theorem popLast_sound (f L : Forest) (x : Tree) (h : f.popLast=some (L,x)) :
    f=L.app (.cons x .nil) := by
  cases f with
  | nil => simp [Forest.popLast] at h
  | cons a t =>
    cases t with
    | nil =>
      simp [Forest.popLast] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | cons b t =>
      simp only [Forest.popLast] at h
      cases ht : (Forest.cons b t).popLast with
      | none => simp [ht] at h
      | some v =>
        rcases v with ⟨A,y⟩
        simp [ht] at h
        obtain ⟨rfl,rfl⟩ := h
        have he := popLast_sound (.cons b t) A y ht
        simp [Forest.app,← he]
termination_by structural f

theorem popLast_append (L : Forest) (x : Tree) :
    (L.app (.cons x .nil)).popLast=some (L,x) := by
  cases L with
  | nil => rfl
  | cons a t =>
    have ih := popLast_append t x
    cases h : t.app (.cons x .nil) with
    | nil => simp [h,Forest.popLast] at ih
    | cons b v =>
      change (Forest.cons a (t.app (.cons x .nil))).popLast = _
      rw [h]
      simp only [Forest.popLast]
      rw [h] at ih
      rw [ih]
      rfl
termination_by structural L

def bumpAfterOne (x : Nat) : Nat := if x=1 then 1 else x+1
def dropAfterOne (x : Nat) : Nat := if x=1 then 1 else x-1

/-- The theta case (iii) local rotation. The forest is first expanded by
leaf 2; X is the subtree immediately preceding 1 and Y its last child. -/
def thetaRotate (u : Forest) : Forest :=
  let expanded := Forest.cons (.node 2 .nil) (u.relabel bumpAfterOne)
  match expanded.splitLabel 1 with
  | some (L,C,R) =>
    match L.popLast,C.popLast with
    | some (P,X), some (V,Y) => P.app (.cons (.node 1 (.cons X V)) (.cons Y R))
    | _,_ => expanded
  | none => expanded

def thetaBody (go : Forest → Forest) (f : Forest) : Forest :=
  match f.splitLabel 1 with
  | none => f
  | some (L,.nil,R) => thetaRotate (go (contract L .nil R))
  | some (L,.cons a C,R) =>
    let V := Forest.cons a C
    addInternal (go (contract L V R)) L.len V.len

/-- Case (i) equation in the literature: remove n, shift remaining labels,
and insert a first leaf 1. This more direct specification is also exposed
for using structural proofs of the inverse. -/
def theta : Nat → Forest → Forest
  | 0,f => f
  | n+1,f =>
    match f.popLast with
    | some (L,.node x .nil) =>
      if x=n+1 then addLeaf L else thetaBody (theta n) f
    | _ => thetaBody (theta n) f

end PoweredCatalan.CallanGrowth
