import CallanTheta

namespace PoweredCatalan.CallanGrowth

def rotateBefore (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest) : Forest :=
  P.app (.cons X (.cons (.node 1 (C.app (.cons Y .nil))) R))

def rotateAfter (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest) : Forest :=
  P.app (.cons (.node 1 (.cons X C)) (.cons Y R))

theorem rotate_leaf_order (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest) :
    (rotateAfter P X C Y R).leaves=(rotateBefore P X C Y R).leaves := by
  cases C <;> simp [rotateBefore,rotateAfter,Forest.app,Forest.leaves,Tree.leaves,List.append_assoc]

theorem rotate_labels (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest) :
    (rotateAfter P X C Y R).labels.Perm (rotateBefore P X C Y R).labels := by
  simp only [rotateBefore,rotateAfter,Forest.labels_app,Forest.labels,Tree.labels,
    List.append_nil,List.cons_append]
  have h := List.perm_append_comm (l₁ := [1]) (l₂ := X.labels)
  have hh := h.append_right (C.labels ++ (Y.labels ++ R.labels))
  have h2 := hh.append_left P.labels
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using h2

theorem rotate_degree (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest) :
    (rotateAfter P X C Y R).len=(rotateBefore P X C Y R).len := by
  simp [rotateBefore,rotateAfter,Forest.len]

theorem Forest.after_ignore_nonempty (C : Forest) (p q : Option Nat) :
    C ≠ .nil → C.after p=C.after q := fun h => Forest.after_irrel C h p q

theorem lastLeaf_append_right (C : Forest) (Y : Tree) :
    (Tree.node 1 (C.app (.cons Y .nil))).lastLeaf=Y.lastLeaf := by
  simp [Tree.lastLeaf,Forest.after_app,Forest.after]

theorem lastLeaf_group_before (X : Tree) (C : Forest) :
    some (Tree.node 1 (Forest.cons X C)).lastLeaf = C.after (some X.lastLeaf) := by
  have ne : Forest.cons X C≠.nil := by intro h; cases h
  obtain ⟨v,_,h⟩ := Forest.after_some (.cons X C) ne none
  change C.after (some X.lastLeaf)=some v at h
  simp [Tree.lastLeaf,Forest.after,h]

/-- Score balance for source case (iii): only unary vertex 1 may change
its point under the local rotation. The expression is valid for any
prefix threshold, so recursive use can instantiate it with no predecessor. -/
theorem rotate_score_balance (prior : Option Nat) (P : Forest) (X : Tree)
    (C : Forest) (Y : Tree) (R : Forest) :
    (rotateAfter P X C Y R).score prior + markHead (C.len+1) 1 (some X.lastLeaf) =
      (rotateBefore P X C Y R).score prior + markHead (C.len+1) 1 (P.after prior) := by
  simp only [rotateAfter,rotateBefore,Forest.score_app,Forest.score,
    Tree.score,Forest.len_app,Forest.len,lastLeaf_append_right,lastLeaf_group_before,
    Nat.zero_add,Nat.add_zero]
  omega

/-- Replacing one last root leaf by a first leaf is score-neutral after the
source's relabeling. -/
theorem theta_case1_score (n : Nat) (L : Forest) (h : IsCallan (n+1) (L.app (.cons (.node (n+1) .nil) .nil))) :
    (theta (n+1) (L.app (.cons (.node (n+1) .nil) .nil))).score none =
      (L.app (.cons (.node (n+1) .nil) .nil)).score none := by
  have pos : ∀ x∈L.labels,0<x := by
    intro x hx
    have hx' : x∈(L.app (.cons (.node (n+1) .nil) .nil)).labels := by
      simp [Forest.labels,Tree.labels,hx]
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx')
    omega
  simp only [theta,popLast_append,ite_true]
  rw [addLeaf_score L pos,Forest.score_app]
  simp [Forest.score,Tree.score,Forest.len,markHead]

/-- The recursive source case (ii) is score-neutral provided its smaller
recursive result has the same degree and score and still has positive labels.
This lemma is local to the supplied smaller result and contains no fake global
induction hypothesis. -/
theorem theta_case2_score_local {n : Nat} (L C R U : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R)))
    (nonempty : 0<C.len)
    (hLen : U.len=(contract L C R).len)
    (hScore : U.score none=(contract L C R).score none)
    (posU : ∀ x∈U.labels,0<x) :
    (addInternal U L.len C.len).score none=
      (L.app (.cons (.node 1 C) R)).score none := by
  have hv : L.len+C.len≤U.len := by rw [hLen,contract_len]; omega
  rw [addInternal_score _ _ _ hv nonempty posU,hScore]
  have hC : ∀ x∈(contract L C R).labels,0<x := by
    intro x hx
    rw [contract,Forest.labels_relabel] at hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have hz' := contract_raw_min L C R h z hz
    omega
  have hVC : L.len+C.len≤(contract L C R).len := by rw [contract_len]; omega
  have hh := addInternal_score (contract L C R) L.len C.len hVC nonempty hC
  rw [contract_rebuild_internal L C R h] at hh
  exact hh.symm

end PoweredCatalan.CallanGrowth
