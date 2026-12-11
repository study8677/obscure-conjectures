import Std

namespace AwgnThirteenthScratch

theorem site_budget (k s excess regular : Nat)
    (rankLower : k ≤ s)
    (sites : 2*s+excess+regular=2*k+13) :
    s-k≤6 ∧ 2*(s-k)+excess+regular=13 := by omega

theorem maximal_residual_routes (k s excess regular : Nat)
    (rankLower : k ≤ s)
    (sites : 2*s+excess+regular=2*k+13) (rankMax : s-k=6) :
    (excess=0 ∧ regular=1) ∨ (excess=1 ∧ regular=0) := by omega

/-- Removing trailing, leading and interior zero contributions preserves mass. -/
theorem sum_positive_filter (l : List Nat) :
    (l.filter (fun n=>decide (0<n))).sum=l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    by_cases h : 0<n
    · simp [h,ih]
    · have z : n=0 := by omega
      simp [z,ih]

/-- All positive allocations of a three-site excess. Order is retained. -/
theorem positive_sum_three (l : List Nat) (pos : ∀ x∈l,0<x) (tot : l.sum=3) :
    l=[3] ∨ l=[1,2] ∨ l=[2,1] ∨ l=[1,1,1] := by
  cases l with
  | nil => simp at tot
  | cons x tl =>
    have hx := pos x (by simp)
    cases tl with
    | nil =>
      simp at tot
      exact Or.inl (by simp [tot])
    | cons y tl =>
      have hy := pos y (by simp)
      cases tl with
      | nil =>
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at tot
        have pair : (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by omega
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      | cons z tl =>
        have hz := pos z (by simp)
        cases tl with
        | nil =>
          simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at tot
          have a : x=1 := by omega
          have b : y=1 := by omega
          have c : z=1 := by omega
          exact Or.inr (Or.inr (Or.inr (by simp [a,b,c])))
        | cons w tl =>
          have hw := pos w (by simp)
          simp only [List.sum_cons] at tot
          omega

#print axioms site_budget
#print axioms maximal_residual_routes
#print axioms sum_positive_filter
#print axioms positive_sum_three

end AwgnThirteenthScratch
