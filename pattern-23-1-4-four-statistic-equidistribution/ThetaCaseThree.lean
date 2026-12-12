import CallanThreshold

namespace PoweredCatalan.CallanGrowth

/-- Exact point recovery under the case (iii) rotation in a valid
expanded forest: if the old prefix is empty and 1 is unary then it is
promoted to the first-subtree position; otherwise every point is retained. -/
theorem rotate_score_recovery (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest)
    (hX : 1<X.lastLeaf) (hP : ∀ a∈P.leaves,1<a) :
    (rotateAfter P X C Y R).score none =
      (rotateBefore P X C Y R).score none +
        (if C.len=0 ∧ P.len=0 then 1 else 0) := by
  have hb := rotate_score_balance none P X C Y R
  by_cases hC : C.len=0
  · rw [hC] at hb
    by_cases empty : P=.nil
    · subst P
      simp [hC,Forest.len,Forest.after,markHead,show X.lastLeaf≠0 by omega] at hb ⊢
      exact hb
    · obtain ⟨v,hv,he⟩ := Forest.after_some P empty none
      have not0 : P.len≠0 := fun g => empty ((Forest.len_eq_zero P).mp g)
      have pv := hP v hv
      rw [he] at hb
      simp [hC,not0,markHead,show X.lastLeaf≠0 by omega,show v≠0 by omega] at hb ⊢
      exact hb
  · have hg : 2≤C.len+1 := by omega
    simp [hC,markHead,hg] at hb ⊢
    omega

end PoweredCatalan.CallanGrowth
