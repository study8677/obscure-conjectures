import AWGNMovingNormal
namespace AwgnCompletion
local notation "R" => RatCompletion
noncomputable def mass (xs : List R) : R := xs.foldr (· + ·) 0

noncomputable def pairs : List R → R
  | [] => 0
  | a :: xs => a * mass xs + pairs xs

noncomputable def squares : List R → R
  | [] => 0
  | a :: xs => a * a + squares xs

theorem square_mass (xs : List R) :
    mass xs * mass xs = 2 * pairs xs + squares xs := by
  induction xs with
  | nil => simp [mass, pairs, squares] <;> grind
  | cons a xs ih =>
    simp only [mass, List.foldr_cons, pairs, squares] at *
    grind

theorem square_mass_le_max (xs : List R) (m : R)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ m) :
    squares xs ≤ m * mass xs := by
  induction xs with
  | nil => simp [squares, mass] <;> grind
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (by
      intro v hv
      exact h v (by simp [hv]))
    have hm : a*a ≤ m*a := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha.2 ha.1
    simp only [mass, List.foldr_cons, squares] at *
    grind

theorem squares_nonneg (xs : List R) : 0 ≤ squares xs := by
  induction xs with
  | nil => simp [squares] <;> grind
  | cons x xs ih =>
    have hx : 0 ≤ x*x := by
      by_cases h : 0 ≤ x
      · exact AwgnFieldToolkit.mul_nonneg h h
      · have hn : 0 ≤ -x := by grind
        have hy := AwgnFieldToolkit.mul_nonneg hn hn
        grind
    simp only [squares]
    grind

theorem real_kept_mass
    (xs ys : List R) (a b : R)
    (ha : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ a) (hb : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ b) :
    mass xs * mass ys ≤ pairs (a :: xs) + pairs (b :: ys) := by
  have h₁ := square_mass xs
  have h₂ := square_mass ys
  have h₃ := square_mass_le_max xs a ha
  have h₄ := square_mass_le_max ys b hb
  have hn₁ : 0 ≤ a * mass xs := AwgnFieldToolkit.le_trans (squares_nonneg xs) h₃
  have hn₂ : 0 ≤ b * mass ys := AwgnFieldToolkit.le_trans (squares_nonneg ys) h₄
  have h₅ : 0 ≤ (mass xs - mass ys) * (mass xs - mass ys) := by
    by_cases h : 0 ≤ mass xs - mass ys
    · exact AwgnFieldToolkit.mul_nonneg h h
    · have h' : 0 ≤ -(mass xs - mass ys) := by grind
      have hh := AwgnFieldToolkit.mul_nonneg h' h'
      grind
  have h₆ : 2*(mass xs * mass ys) ≤ mass xs * mass xs + mass ys * mass ys := by
    clear h₁ h₂ h₃ h₄ ha hb
    grind
  have h₇ : mass xs * mass xs ≤ 2*pairs (a :: xs) := by
    simp only [pairs]
    rw [h₁]
    clear h₂ h₄ h₅ h₆ ha hb
    grind
  have h₈ : mass ys * mass ys ≤ 2*pairs (b :: ys) := by
    simp only [pairs]
    rw [h₂]
    clear h₁ h₃ h₅ h₆ h₇ ha hb
    grind
  clear h₁ h₂ h₃ h₄ h₅ ha hb hn₁ hn₂
  grind


theorem kept_cross_scaled_bound (s u v a b C : R)
    (hs : 0≤s) (hu : 0≤u) (hv : 0≤v) (ha : u≤a) (hb : v≤b)
    (hA : s*u*a≤C) (hB : s*v*b≤C) :
    0≤s*u*v ∧ s*u*v≤C := by
  refine ⟨AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hs hu) hv,?_⟩
  by_cases h : v≤a
  · exact AwgnFieldToolkit.le_trans
      (AwgnFieldToolkit.mul_le_mul_of_nonneg_left h (AwgnFieldToolkit.mul_nonneg hs hu)) hA
  · have H : u≤b := by grind
    have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (AwgnFieldToolkit.mul_nonneg hs hv)
    grind

theorem kept_mass_scaled (xs ys : List R) (a b s : R)
    (ha : ∀ x ∈ xs, 0≤x ∧ x≤a) (hb : ∀ y ∈ ys,0≤y ∧ y≤b)
    (hs : 0≤s) : 0≤s*(pairs (a::xs)+pairs (b::ys)-mass xs*mass ys) := by
  have H := real_kept_mass xs ys a b ha hb
  apply AwgnFieldToolkit.mul_nonneg hs
  grind

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
