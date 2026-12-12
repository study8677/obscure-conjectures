import Std

namespace PoweredCatalan.RightRecords

def dominates (x : Nat) (tail : List Nat) : Bool :=
  tail.all fun y => decide (y < x)

def marks : List Nat → List Nat
  | [] => []
  | x::xs =>
    if dominates x xs then x::marks xs else marks xs

theorem dominates_append (x : Nat) (L R : List Nat) :
    dominates x (L ++ R) = (dominates x L && dominates x R) := by
  simp [dominates, List.all_append]

theorem dominates_zero (x : Nat) (R : List Nat) :
    dominates x (0::R) = (decide (0<x) && dominates x R) := rfl

theorem marks_zero_prefix (R : List Nat) (hr : R ≠ []) :
    marks (0::R) = marks R := by
  cases R with
  | nil => contradiction
  | cons y ys => simp [marks, dominates]

/-- Full right-record value list factorization, including the threshold zero
    for the separating minimum. -/
theorem marks_split (L R : List Nat) (hr : R ≠ []) :
    marks (L ++ 0::R) =
      ((marks L).filter fun x => decide (0 < x) && dominates x R) ++ marks R := by
  induction L with
  | nil => simp [marks, marks_zero_prefix R hr]
  | cons x xs ih =>
    have hd : dominates x (xs ++ 0::R) =
        (dominates x xs && (decide (0<x) && dominates x R)) := by
      rw [dominates_append, dominates_zero]
    simp only [List.cons_append, marks, hd]
    rw [ih]
    cases h1 : dominates x xs <;> cases h2 : (decide (0<x) && dominates x R) <;>
      simp_all

theorem dominates_correct (x : Nat) (w : List Nat) :
    dominates x w = true ↔ ∀ y ∈ w, y < x := by
  simp [dominates, List.all_eq_true]

theorem small_filter_left_empty (L R : List Nat) (c : Nat)
    (guard : ∃ z∈R, c ≤ z) :
    (((marks L).filter fun x => decide (0<x) && dominates x R).filter
      fun x => decide (x≤c)) = [] := by
  rcases guard with ⟨z,hz,hcz⟩
  rw [List.filter_filter]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  by_cases hh : dominates x R = true
  · have hzx := (dominates_correct x R).mp hh z hz
    simp [hh]
    omega
  · simp [show dominates x R = false from Bool.eq_false_iff.mpr hh]

theorem small_marks_split (L R : List Nat) (c : Nat)
    (guard : ∃ z∈R, c ≤ z) :
    (marks (L ++ 0::R)).filter (fun x => decide (x≤c)) =
      (marks R).filter (fun x => decide (x≤c)) := by
  have nonempty : R ≠ [] := by
    intro h
    obtain ⟨x,hx,_⟩ := guard
    simp [h] at hx
  rw [marks_split L R nonempty, List.filter_append, small_filter_left_empty L R c guard]
  rfl

end PoweredCatalan.RightRecords
