import OrderedFieldGram

namespace AwgnFieldProjection

noncomputable section
open Classical
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem finSum_single {n : Nat} (f : Fin n → F) (i : Fin n) :
    finSum (fun j => if j=i then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert i
    apply Fin.cases
    · rw [finSum_succ]
      simp [Fin.succ_ne_zero, finSum_zero, AwgnFieldToolkit.add_zero]
    · intro j
      rw [finSum_succ]
      have h : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [h, Fin.succ_inj, ih, AwgnFieldToolkit.zero_add]

def basisVec {n : Nat} (i : Fin n) (j : Fin n) : F := if j=i then 1 else 0

theorem dot_basis_left {n : Nat} (y : Fin n → F) (i : Fin n) :
    dot (basisVec i) y = y i := by
  unfold dot
  have H : (fun j => basisVec i j * y j) = fun j => if j=i then y j else 0 := by
    funext j
    by_cases h : j=i
    · simp [basisVec,h,Lean.Grind.Semiring.one_mul]
    · simp [basisVec,h,Lean.Grind.Semiring.zero_mul]
  rw [H,finSum_single]

theorem radical_kernel {n : Nat} (R : Fin n → Fin n → F) (x : Fin n → F)
    (hs : ∀ i j, R i j=R j i)
    (hp : ∀ z, 0 ≤ bilateral R z z) (hx : bilateral R x x=0) :
    ∀ i, matVec R x i=0 := by
  intro i
  have H := quadratic_zero_radical R x (basisVec i) hs hp hx
  rw [bilateral_symm R x (basisVec i) hs] at H
  unfold bilateral at H
  rwa [dot_basis_left] at H

def absVec {n : Nat} (x : Fin n → F) (i : Fin n) :=
  if 0 ≤ x i then x i else -x i

theorem absVec_nonneg {n : Nat} (x : Fin n → F) (i : Fin n) :
    0 ≤ absVec x i := by
  unfold absVec
  split <;> grind

theorem absVec_zero_iff {n : Nat} (x : Fin n → F) (i : Fin n) :
    absVec x i=0 ↔ x i=0 := by
  unfold absVec
  split <;> grind

theorem absVec_square {n : Nat} (x : Fin n → F) (i : Fin n) :
    absVec x i * absVec x i = x i*x i := by
  unfold absVec
  split <;> grind

theorem absVec_prod_ge {n : Nat} (x : Fin n → F) (i j : Fin n) :
    x i*x j ≤ absVec x i * absVec x j := by
  unfold absVec
  by_cases hi : 0 ≤ x i
  · by_cases hj : 0 ≤ x j
    · simp [hi,hj]
    · have hj' : 0 ≤ -x j := by grind
      have hnon := AwgnFieldToolkit.mul_nonneg hi hj'
      simp only [hi,hj,↓reduceIte]
      grind
  · by_cases hj : 0 ≤ x j
    · have hi' : 0 ≤ -x i := by grind
      have hnon := AwgnFieldToolkit.mul_nonneg hi' hj
      simp only [hi,hj,↓reduceIte]
      grind
    · simp only [hi,hj,↓reduceIte]
      grind

theorem absolute_psd_energy_le {n : Nat} (R : Fin n → Fin n → F) (x : Fin n → F)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0) :
    bilateral R (absVec x) (absVec x) ≤ bilateral R x x := by
  rw [bilateral_rows, bilateral_rows]
  apply finSum_le
  intro i
  apply finSum_le
  intro j
  by_cases h : i=j
  · subst j
    rw [absVec_square]
    exact AwgnFieldToolkit.le_refl
  · have hr : 0 ≤ -(R i j) := by have H := hz i j h; grind
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (absVec_prod_ge x i j) hr
    simp only [AwgnFieldToolkit.neg_mul] at H
    grind

theorem positive_kernel_of_singular_connected
    {n : Nat} (R : Fin n → Fin n → F) (x : Fin n → F)
    (hs : ∀ i j, R i j=R j i)
    (hp : ∀ z, 0 ≤ bilateral R z z)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0)
    (conn : ∀ i j, Walk R i j)
    (hk : ∀ i, matVec R x i=0)
    (hn : ∃ i, x i ≠ 0) :
    (∀ i, matVec R (absVec x) i=0) ∧ (∀ i, 0 < absVec x i) := by
  have hx : bilateral R x x=0 := by
    unfold bilateral dot
    simp [hk, AwgnFieldToolkit.mul_zero, finSum_zero]
  have hq := absolute_psd_energy_le R x hz
  rw [hx] at hq
  have χα := AwgnFieldToolkit.le_antisymm hq (hp (absVec x))
  have H := radical_kernel R (absVec x) hs hp χα
  obtain ⟨j,hj⟩ := hn
  refine ⟨H,nonnegative_kernel_strictly_positive R (absVec x) hz conn (absVec_nonneg x) H ?_⟩
  exact ⟨j, fun h => hj ((absVec_zero_iff x j).mp h)⟩

theorem finite_min {n : Nat} (f : Fin n → F) (i : Fin n) :
    ∃ j, ∀ q, f j ≤ f q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0,?_⟩
      intro q
      refine Fin.cases AwgnFieldToolkit.le_refl (fun j => Fin.elim0 j) q
    | succ n =>
      obtain ⟨j,hj⟩ := ih (fun q => f q.succ) 0
      rcases (AwgnFieldToolkit.le_total : f 0 ≤ f j.succ ∨ f j.succ ≤ f 0) with ht | ht
      · refine ⟨0,?_⟩
        intro q
        refine Fin.cases AwgnFieldToolkit.le_refl (fun b => ?_) q
        exact AwgnFieldToolkit.le_trans ht (hj b)
      · refine ⟨j.succ,?_⟩
        intro q
        exact Fin.cases ht hj q

theorem matVec_scale {n : Nat} (R : Fin n → Fin n → F) (a : F) (x : Fin n → F) :
    matVec R (fun i => a*x i) = fun i => a*matVec R x i := by
  funext i
  unfold matVec
  rw [←finSum_scale]
  congr
  funext j
  grind

theorem connected_kernel_unique_of_positive
    {n : Nat} (R : Fin n → Fin n → F) (u w : Fin n → F)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0)
    (conn : ∀ i j, Walk R i j)
    (hu : ∀ i, 0 < u i)
    (hu0 : ∀ i, matVec R u i=0)
    (hw0 : ∀ i, matVec R w i=0)
    (i : Fin n) : ∃ scale : F, ∀ j, w j=scale*u j := by
  obtain ⟨i, hi⟩ := finite_min (fun a => w a / u a) i
  let scale := w i/u i
  let z := fun j => w j - scale*u j
  have hnon : ∀ j, 0 ≤ z j := by
    intro j
    have hp : 0 ≤ u j := AwgnFieldToolkit.le_of_lt (hu j)
    have hn : u j ≠ 0 := by have hh := hu j; grind
    have hlo := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hi j) hp
    rw [AwgnFieldToolkit.div_mul_cancel hn] at hlo
    change scale*u j≤w j at hlo
    change 0 ≤ w j-scale*u j
    grind
  have hi0 : z i=0 := by
    have hn : u i ≠ 0 := by have hh := hu i; grind
    unfold z scale
    rw [AwgnFieldToolkit.div_mul_cancel hn]
    grind
  have hk : ∀ j, matVec R z j=0 := by
    intro j
    unfold z
    rw [matVec_sub, matVec_scale]
    simp [hu0,hw0] <;> grind
  have Hall : ∀ j, z j=0 := by
    intro j
    by_cases hn : z j=0
    · exact hn
    have hp := nonnegative_kernel_strictly_positive R z hz conn hnon hk ⟨j,hn⟩ i
    grind
  refine ⟨scale,?_⟩
  intro j
  have H := Hall j
  change w j-scale*u j=0 at H
  grind

end

end AwgnFieldProjection

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
