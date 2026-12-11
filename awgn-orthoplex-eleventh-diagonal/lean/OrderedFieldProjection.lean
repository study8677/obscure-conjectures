import OrderedFieldToolkit

namespace AwgnFieldProjection

noncomputable section
open Classical
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def finSum {n : Nat} (f : Fin n → F) : F :=
  (List.ofFn f).foldr (· + ·) 0

theorem finSum_zero_size (f : Fin 0 → F) : finSum f = 0 := by
  simp [finSum, List.ofFn_zero]

theorem finSum_succ {n : Nat} (f : Fin (n+1) → F) :
    finSum f = f 0 + finSum (fun i => f i.succ) := by
  simp [finSum, List.ofFn_succ]

theorem finSum_le {n : Nat} (f g : Fin n → F)
    (h : ∀ i, f i ≤ g i) : finSum f ≤ finSum g := by
  induction n with
  | zero => rw [finSum_zero_size f, finSum_zero_size g]; exact AwgnFieldToolkit.le_refl
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    have h0 := h 0
    have hs := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    grind

theorem finSum_zero {n : Nat} : finSum (n:=n) (fun _ => (0:F)) = 0 := by
  induction n with
  | zero => exact finSum_zero_size _
  | succ n ih => rw [finSum_succ, ih]; grind

theorem finSum_nonpos {n : Nat} (f : Fin n → F)
    (h : ∀ i, f i ≤ 0) : finSum f ≤ 0 := by
  have hh := finSum_le f (fun _ => 0) h
  rwa [finSum_zero] at hh

theorem finSum_nonneg {n : Nat} (f : Fin n → F)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  have hh := finSum_le (fun _ => 0) f h
  rwa [finSum_zero] at hh

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp only [finSum_zero_size]; grind
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

def dot {n : Nat} (x y : Fin n → F) : F := finSum fun i => x i * y i

def matVec {n : Nat} (R : Fin n → Fin n → F) (v : Fin n → F) :
    Fin n → F := fun i => finSum fun j => R i j * v j

theorem dot_sub {n : Nat} (x y z : Fin n → F) :
    dot x (fun i => y i - z i) = dot x y - dot x z := by
  unfold dot
  conv => lhs; arg 1; intro i; rw [show x i * (y i - z i) = x i*y i - x i*z i by grind]
  exact finSum_sub _ _

theorem matVec_sub {n : Nat} (R : Fin n → Fin n → F) (x y : Fin n → F) :
    matVec R (fun i => x i - y i) = fun i => matVec R x i - matVec R y i := by
  funext i
  unfold matVec
  conv => lhs; arg 1; intro j; rw [show R i j * (x j - y j) = R i j*x j - R i j*y j by grind]
  exact finSum_sub _ _

def plus {n : Nat} (x : Fin n → F) : Fin n → F :=
  fun i => if 0 ≤ x i then x i else 0

def minus {n : Nat} (x : Fin n → F) : Fin n → F :=
  fun i => if 0 ≤ x i then 0 else -x i

theorem plus_nonneg {n : Nat} (x : Fin n → F) (i : Fin n) : 0 ≤ plus x i := by
  unfold plus
  split <;> grind

theorem minus_nonneg {n : Nat} (x : Fin n → F) (i : Fin n) : 0 ≤ minus x i := by
  unfold minus
  split <;> grind

theorem plus_minus {n : Nat} (x : Fin n → F) :
    (fun i => plus x i - minus x i) = x := by
  funext i
  unfold plus minus
  split <;> grind

theorem disjoint_pos_neg {n : Nat} (x : Fin n → F) (i : Fin n) :
    plus x i = 0 ∨ minus x i = 0 := by
  unfold plus minus
  split <;> grind

theorem bilinear_nonpos_disjoint {n : Nat} (R : Fin n → Fin n → F)
    (x : Fin n → F)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0) :
    dot (minus x) (matVec R (plus x)) ≤ 0 := by
  apply finSum_nonpos
  intro i
  rcases disjoint_pos_neg x i with hii | hz0
  · have hrow : matVec R (plus x) i ≤ 0 := by
      apply finSum_nonpos
      intro j
      by_cases heq : i=j
      · subst j; rw [hii, AwgnFieldToolkit.mul_zero]; exact AwgnFieldToolkit.le_refl
      · have hr := hz i j heq
        have hp := plus_nonneg x j
        have hh := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hr hp
        rwa [AwgnFieldToolkit.zero_mul] at hh
    have hm := minus_nonneg x i
    have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hrow hm
    rwa [AwgnFieldToolkit.mul_zero] at h
  · rw [hz0, AwgnFieldToolkit.zero_mul]
    exact AwgnFieldToolkit.le_refl

theorem z_matrix_inverse_nonnegative {n : Nat} (R : Fin n → Fin n → F)
    (x y : Fin n → F)
    (hp : ∀ v, (∃ i, v i ≠ 0) → 0 < dot v (matVec R v))
    (hz : ∀ i j, i ≠ j → R i j ≤ 0)
    (hy : ∀ i, 0 ≤ y i)
    (hx : matVec R x = y) :
    ∀ i, 0 ≤ x i := by
  intro i
  by_cases h : 0 ≤ x i
  · exact h
  exfalso
  have hn : minus x i ≠ 0 := by
    unfold minus
    simp only [h, ↓reduceIte]
    grind
  have hpd := hp (minus x) ⟨i, hn⟩
  have hb := bilinear_nonpos_disjoint R x hz
  have hd : 0 ≤ dot (minus x) y :=
    finSum_nonneg _ (fun j => AwgnFieldToolkit.mul_nonneg (minus_nonneg x j) (hy j))
  have hv : matVec R x = fun i => matVec R (plus x) i - matVec R (minus x) i := by
    calc
      matVec R x = matVec R (fun j => plus x j - minus x j) :=
        congrArg (matVec R) (plus_minus x).symm
      _ = _ := matVec_sub R (plus x) (minus x)
  have he : dot (minus x) y =
      dot (minus x) (matVec R (plus x)) - dot (minus x) (matVec R (minus x)) := by
    rw [← hx, hv, dot_sub]
  grind

end

end AwgnFieldProjection

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut audited : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      audited := audited+1
  logInfo m!"audited {audited} local declarations"
