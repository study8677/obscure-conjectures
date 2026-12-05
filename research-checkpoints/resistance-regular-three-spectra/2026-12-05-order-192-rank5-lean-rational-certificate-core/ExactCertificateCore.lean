import Lean

namespace RankFiveCertificate

def sumAt {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

@[simp] theorem sumAtNil {α : Type} (f : α → Int) :
    sumAt [] f = 0 := rfl

@[simp] theorem sumAtCons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumAt (x :: xs) f = f x + sumAt xs f := rfl

theorem sumCongr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) :
    sumAt xs f = sumAt xs g := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [sumAtCons, hx, ht]

theorem sumAdd {α : Type} (xs : List α) (f g : α → Int) :
    sumAt xs (fun x => f x + g x) = sumAt xs f + sumAt xs g := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [sumAtCons, ih]
    omega

theorem sumMulLeft {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    sumAt xs (fun x => a * f x) = a * sumAt xs f := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [sumAtCons, ih, Int.mul_add]

theorem sumMulRight {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    sumAt xs (fun x => f x * a) = sumAt xs f * a := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [sumAtCons, ih, Int.add_mul]

theorem sumNonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumAt xs f := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [sumAtCons]
    omega

theorem sumMono {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumAt xs f ≤ sumAt xs g := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [sumAtCons]
    omega

theorem sumZero {α : Type} (xs : List α) :
    sumAt xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => simp
  | cons x tail ih => simp [ih]

theorem sumSwap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumAt xs (fun x => sumAt ys (f x)) = sumAt ys (fun y => sumAt xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumZero]
  | cons x tail ih =>
    simp only [sumAtCons, ih, sumAdd]

def rowEval (cols : List Nat) (a x : Nat → Int) : Int :=
  sumAt cols (fun j => a j * x j)

theorem weightedRows
    (rows cols : List Nat) (a : Nat → Nat → Int) (y x : Nat → Int) :
    sumAt rows (fun i => y i * rowEval cols (a i) x) =
      rowEval cols (fun j => sumAt rows (fun i => y i * a i j)) x := by
  unfold rowEval
  calc
    sumAt rows (fun i => y i * sumAt cols (fun j => a i j * x j)) =
        sumAt rows (fun i => sumAt cols (fun j => (y i * a i j) * x j)) := by
      apply sumCongr
      intro i _
      simp only [Int.mul_assoc, sumMulLeft]
    _ = sumAt cols (fun j => sumAt rows (fun i => (y i * a i j) * x j)) :=
      sumSwap rows cols (fun i j => (y i * a i j) * x j)
    _ = sumAt cols (fun j => sumAt rows (fun i => y i * a i j) * x j) := by
      apply sumCongr
      intro j _
      exact sumMulRight rows (x j) (fun i => y i * a i j)

theorem weightedContradiction
    (rows cols : List Nat) (a : Nat → Nat → Int) (b y x : Nat → Int)
    (hx : ∀ j ∈ cols, 0 ≤ x j)
    (hrow : ∀ i ∈ rows, y i * rowEval cols (a i) x ≤ y i * b i)
    (hc : ∀ j ∈ cols, 0 ≤ sumAt rows (fun i => y i * a i j))
    (hb : sumAt rows (fun i => y i * b i) < 0) :
    False := by
  have hupper := sumMono rows (fun i => y i * rowEval cols (a i) x) (fun i => y i * b i) hrow
  rw [weightedRows] at hupper
  have hlower : 0 ≤ rowEval cols (fun j => sumAt rows (fun i => y i * a i j)) x := by
    apply sumNonneg
    intro j hj
    exact Int.mul_nonneg (hc j hj) (hx j hj)
  omega

theorem mixedCertificateContradiction
    (rows cols : List Nat) (a : Nat → Nat → Int) (b y x : Nat → Int) (equality : Nat → Bool)
    (hx : ∀ j ∈ cols, 0 ≤ x j)
    (heq : ∀ i ∈ rows, equality i = true → rowEval cols (a i) x = b i)
    (hle : ∀ i ∈ rows, equality i = false → rowEval cols (a i) x ≤ b i)
    (hw : ∀ i ∈ rows, equality i = false → 0 ≤ y i)
    (hc : ∀ j ∈ cols, 0 ≤ sumAt rows (fun i => y i * a i j))
    (hb : sumAt rows (fun i => y i * b i) < 0) :
    False := by
  apply weightedContradiction rows cols a b y x hx _ hc hb
  intro i hi
  cases flag : equality i
  · exact Int.mul_le_mul_of_nonneg_left (hle i hi flag) (hw i hi flag)
  · simp [heq i hi flag]

theorem compactLowerContradiction
    (rows cols : List Nat) (a : Nat → Nat → Int) (b y x : Nat → Int) (lower : Int)
    (heq : ∀ i ∈ rows, rowEval cols (a i) x = b i)
    (hlower : lower ≤ rowEval cols (fun j => sumAt rows (fun i => y i * a i j)) x)
    (hupper : sumAt rows (fun i => y i * b i) < lower) :
    False := by
  rw [← weightedRows rows cols a y x] at hlower
  have h := sumCongr rows (fun i => y i * rowEval cols (a i) x) (fun i => y i * b i) (by
    intro i hi
    rw [heq i hi])
  omega

end RankFiveCertificate

#print axioms RankFiveCertificate.weightedRows
#print axioms RankFiveCertificate.weightedContradiction
#print axioms RankFiveCertificate.mixedCertificateContradiction
#print axioms RankFiveCertificate.compactLowerContradiction

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localNames := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localNames do
    for a in (← collectAxioms n) do
      unless permitted.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {localNames.size} local declarations."
