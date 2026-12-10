import Lean

namespace AwgnScalarSelection

def pairMass : List Nat → Nat
  | [] => 0
  | a :: xs => a * xs.sum + pairMass xs

def squareMass : List Nat → Nat
  | [] => 0
  | a :: xs => a * a + squareMass xs

theorem square_sum (xs : List Nat) :
    xs.sum * xs.sum = 2 * pairMass xs + squareMass xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [List.sum_cons, pairMass, squareMass, Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm xs.sum a, ih]
    omega

theorem squares_le_max_mul (xs : List Nat) (m : Nat)
    (h : ∀ a ∈ xs, a ≤ m) : squareMass xs ≤ m * xs.sum := by
  induction xs with
  | nil => simp [squareMass]
  | cons a xs ih =>
    have ha : a * a ≤ m * a := Nat.mul_le_mul_right a (h a (by simp))
    have hb : squareMass xs ≤ m * xs.sum := ih (by
      intro b hb
      exact h b (by simp [hb]))
    simp only [squareMass, List.sum_cons, Nat.mul_add]
    omega

theorem twice_within_at_least_square (xs : List Nat) (m : Nat)
    (h : ∀ a ∈ xs, a ≤ m) : xs.sum * xs.sum ≤ 2 * pairMass (m :: xs) := by
  have h0 := square_sum xs
  have h1 := squares_le_max_mul xs m h
  simp only [pairMass]
  omega

theorem twice_mul_le_sum_squares (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  have hh : (0 : Int) ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) :=
    by
      by_cases h : (0 : Int) ≤ (a : Int) - (b : Int)
      · exact Int.mul_nonneg h h
      · have h' : (a : Int) - (b : Int) ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos h' h' 
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b : Int) (a : Int)] at hh
  have hh' : (2 : Int) * (a : Int) * (b : Int) ≤ (a : Int)*(a : Int)+(b : Int)*(b : Int) := by
    rw [Int.mul_assoc]
    omega
  exact_mod_cast hh'

theorem kept_pair_mass_nonnegative
    (xs ys : List Nat) (a b : Nat)
    (ha : ∀ x ∈ xs, x ≤ a) (hb : ∀ y ∈ ys, y ≤ b) :
    xs.sum * ys.sum ≤ pairMass (a :: xs) + pairMass (b :: ys) := by
  have h₁ := twice_within_at_least_square xs a ha
  have h₂ := twice_within_at_least_square ys b hb
  have h₃ := twice_mul_le_sum_squares xs.sum ys.sum
  rw [Nat.mul_assoc] at h₃
  omega

theorem kept_pair_count_doubled (p q : Nat) :
    (p+1)*p + (q+1)*q + 2*p*q = (p+q+1)*(p+q) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_assoc, Nat.mul_comm q p]
  omega

theorem singular_count (n k r : Nat) (gap : n ≤ k+3) (rank : n+k ≤ n+r)
    (min_size : 2*r ≤ n+k) : r=k ∨ r=k+1 := by omega

end AwgnScalarSelection

namespace AwgnRational

def mass (xs : List Rat) : Rat := xs.foldr (· + ·) 0

def pairs : List Rat → Rat
  | [] => 0
  | a :: xs => a * mass xs + pairs xs

def squares : List Rat → Rat
  | [] => 0
  | a :: xs => a * a + squares xs

theorem square_mass (xs : List Rat) :
    mass xs * mass xs = 2 * pairs xs + squares xs := by
  induction xs with
  | nil => simp [mass, pairs, squares] <;> grind
  | cons a xs ih =>
    simp only [mass, List.foldr_cons, pairs, squares] at *
    grind

theorem square_mass_le_max (xs : List Rat) (m : Rat)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ m) :
    squares xs ≤ m * mass xs := by
  induction xs with
  | nil => simp [squares, mass]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (by
      intro v hv
      exact h v (by simp [hv]))
    have hm : a*a ≤ m*a := Rat.mul_le_mul_of_nonneg_right ha.2 ha.1
    simp only [mass, List.foldr_cons, squares] at *
    grind

theorem squares_nonneg (xs : List Rat) : 0 ≤ squares xs := by
  induction xs with
  | nil => simp [squares] <;> grind
  | cons x xs ih =>
    have hx : 0 ≤ x*x := by
      by_cases h : 0 ≤ x
      · exact Rat.mul_nonneg h h
      · have hn : 0 ≤ -x := by grind
        have hy := Rat.mul_nonneg hn hn
        grind
    simp only [squares]
    grind

theorem rational_kept_mass
    (xs ys : List Rat) (a b : Rat)
    (ha : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ a) (hb : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ b) :
    mass xs * mass ys ≤ pairs (a :: xs) + pairs (b :: ys) := by
  have h₁ := square_mass xs
  have h₂ := square_mass ys
  have h₃ := square_mass_le_max xs a ha
  have h₄ := square_mass_le_max ys b hb
  have hn₁ : 0 ≤ a * mass xs := Rat.le_trans (squares_nonneg xs) h₃
  have hn₂ : 0 ≤ b * mass ys := Rat.le_trans (squares_nonneg ys) h₄
  have h₅ : 0 ≤ (mass xs - mass ys) * (mass xs - mass ys) := by
    by_cases h : 0 ≤ mass xs - mass ys
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(mass xs - mass ys) := by grind
      have hh := Rat.mul_nonneg h' h'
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

-- Nonnegative e_j satisfying the tangent inequality, regardless of how computed.
structure Term where
  weight : Rat
  score : Rat
  value : Rat

def weights (l : List Term) : Rat := (l.map Term.weight).foldr (· + ·) 0
def values (l : List Term) : Rat := (l.map Term.value).foldr (· + ·) 0
def scoreMass (l : List Term) : Rat := (l.map fun a => a.weight * a.score).foldr (· + ·) 0

theorem weighted_tangent_pre (l : List Term) (cap : Rat)
    (h : ∀ a ∈ l, 0 ≤ a.weight ∧ a.weight ≤ cap ∧ 0 ≤ a.value ∧ 1+a.score ≤ a.value) :
    weights l + scoreMass l ≤ cap * values l := by
  induction l with
  | nil => simp [weights, scoreMass, values] <;> grind
  | cons a l ih =>
    have ha := h a (by simp)
    have hs := ih (by
      intro v hv
      exact h v (by simp [hv]))
    have h1 := Rat.mul_le_mul_of_nonneg_left ha.2.2.2 ha.1
    have h2 := Rat.mul_le_mul_of_nonneg_right ha.2.1 ha.2.2.1
    simp only [weights, scoreMass, values, List.map_cons, List.foldr_cons] at *
    grind

theorem weighted_tangent (l : List Term) (cap : Rat)
    (h : ∀ a ∈ l, 0 ≤ a.weight ∧ a.weight ≤ cap ∧ 0 ≤ a.value ∧ 1+a.score ≤ a.value)
    (hw : weights l=1) : 1 + scoreMass l ≤ cap * values l := by
  rw [← hw]
  exact weighted_tangent_pre l cap h

end AwgnRational

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      n := n + 1
  logInfo m!"audited {n} local declarations"
