import ThetaLocal

namespace PoweredCatalan.CallanGrowth

theorem Forest.roots_subset_labels (f : Forest) (x : Nat) (h : x∈f.roots) :
    x∈f.labels := by
  cases f with
  | nil => simp [Forest.roots] at h
  | cons a t =>
    cases a with
    | node y C =>
      rcases List.mem_cons.mp h with e|hh
      · subst y; simp [Forest.labels,Tree.labels]
      · have ht := Forest.roots_subset_labels t x hh
        simp [Forest.labels,Tree.labels,ht]
termination_by structural f

theorem splitLabel_append_at (L C R : Forest) (x : Nat) (h : x∉L.roots) :
    (L.app (.cons (.node x C) R)).splitLabel x=some (L,C,R) := by
  cases L with
  | nil => simp [Forest.app,Forest.splitLabel]
  | cons a t =>
    cases a with
    | node y s =>
      have neq : x≠y := by intro eq; apply h; simp [Forest.roots,eq]
      have hnt : x∉t.roots := fun e => h (by simp [Forest.roots,e])
      simp [Forest.app,Forest.splitLabel,neq,splitLabel_append_at t C R x hnt]
termination_by structural L

@[simp] theorem Forest.relabel_app (g : Nat → Nat) (L R : Forest) :
    (L.app R).relabel g=(L.relabel g).app (R.relabel g) := by
  cases L with
  | nil => rfl
  | cons a t => simp [Forest.app,Forest.relabel,Forest.relabel_app g t R]
termination_by structural L

mutual
  theorem Tree.relabel_relabel (u v : Nat → Nat) (t : Tree) :
      (t.relabel u).relabel v=t.relabel (v ∘ u) := by
    cases t with
    | node x f => simp [Tree.relabel,Forest.relabel_relabel u v f]
  theorem Forest.relabel_relabel (u v : Nat → Nat) (f : Forest) :
      (f.relabel u).relabel v=f.relabel (v ∘ u) := by
    cases f with
    | nil => rfl
    | cons a t =>
      simp [Forest.relabel,Tree.relabel_relabel u v a,Forest.relabel_relabel u v t]
end

mutual
  theorem Tree.relabel_congr (u v : Nat → Nat) (t : Tree)
      (h : ∀ x∈t.labels, u x=v x) : t.relabel u=t.relabel v := by
    cases t with
    | node x f =>
      have hx := h x (by simp [Tree.labels])
      have hf := Forest.relabel_congr u v f (fun y hy => h y (by simp [Tree.labels,hy]))
      simp [Tree.relabel,hx,hf]
  theorem Forest.relabel_congr (u v : Nat → Nat) (f : Forest)
      (h : ∀ x∈f.labels, u x=v x) : f.relabel u=f.relabel v := by
    cases f with
    | nil => rfl
    | cons a t =>
      have ha := Tree.relabel_congr u v a (fun y hy => h y (by simp [Forest.labels,hy]))
      have ht := Forest.relabel_congr u v t (fun y hy => h y (by simp [Forest.labels,hy]))
      simp [Forest.relabel,ha,ht]
end

mutual
  theorem Tree.relabel_id (t : Tree) : t.relabel id=t := by
    cases t with
    | node x f => simp [Tree.relabel,Forest.relabel_id f]
  theorem Forest.relabel_id (f : Forest) : f.relabel id=f := by
    cases f with
    | nil => rfl
    | cons a t => simp [Forest.relabel,Tree.relabel_id a,Forest.relabel_id t]
end

theorem bump_drop (f : Forest) (pos : ∀ x∈f.labels,0<x) :
    (f.relabel bumpAfterOne).relabel dropAfterOne=f := by
  rw [Forest.relabel_relabel]
  have e : f.relabel (dropAfterOne ∘ bumpAfterOne)=f.relabel id := by
    apply Forest.relabel_congr
    intro x hx
    have px := pos x hx
    by_cases h : x=1
    · simp [bumpAfterOne,dropAfterOne,h]
    · have hh : x≠0 := by omega
      simp [bumpAfterOne,dropAfterOne,h,hh]
  rw [e,Forest.relabel_id]

def undoLocalRotation (f : Forest) : Forest :=
  match f.splitLabel 1 with
  | some (P,.cons X C,.cons Y R) =>
    rotateBefore P X C Y R
  | _ => f

theorem undo_rotation_eq (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest)
    (h : 1∉P.roots) : undoLocalRotation (rotateAfter P X C Y R)=rotateBefore P X C Y R := by
  simp [undoLocalRotation,rotateAfter,splitLabel_append_at P (.cons X C) (.cons Y R) 1 h]

/-- In the expanded forest, theta's local move is the two explicit list
rotations justified in ThetaLocal. This lemmas compares the actual code. -/
theorem thetaRotate_eq (u P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest)
    (expanded : Forest.cons (.node 2 .nil) (u.relabel bumpAfterOne) = rotateBefore P X C Y R)
    (h : 1∉(P.app (.cons X .nil)).roots) :
    thetaRotate u=rotateAfter P X C Y R := by
  unfold thetaRotate
  rw [expanded]
  have g : rotateBefore P X C Y R =
      (P.app (.cons X .nil)).app (.cons (.node 1 (C.app (.cons Y .nil))) R) := by
    simp [rotateBefore,Forest.app_assoc,Forest.app]
  rw [g]
  simp only []
  rw [splitLabel_append_at _ _ _ _ h]
  simp [popLast_append,rotateAfter]

def phiBody (go : Forest → Forest) (f : Forest) : Forest :=
  match f.splitLabel 1 with
  | none => f
  | some (L,C,R) =>
    match f.leaves.head?, R with
    | some 2,.cons _ _ =>
      let expanded := undoLocalRotation f
      match expanded with
      | .cons (.node 2 .nil) S => addLeaf (go (S.relabel dropAfterOne))
      | _ => f
    | _,_ => addInternal (go (contract L C R)) L.len C.len

/-- Executable order-reversing cases for theta's inverse, not yet the global
formal inverse theorem. On ordered valid forests label 1 is a root child. -/
def phi : Nat → Forest → Forest
  | 0,f => f
  | n+1,f =>
    match f with
    | .cons (.node 1 .nil) R => ((R.relabel (fun x => x-1)).app (.cons (.node (n+1) .nil) .nil))
    | _ => phiBody (phi n) f

end PoweredCatalan.CallanGrowth
