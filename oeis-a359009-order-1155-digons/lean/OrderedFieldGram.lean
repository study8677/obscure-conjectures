import OrderedFieldProjection

namespace AwgnFieldProjection

noncomputable section
open Classical
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum_zero_size]; grind
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem finSum_scale {n : Nat} (a : F) (f : Fin n → F) :
    finSum (fun i => a * f i) = a * finSum f := by
  induction n with
  | zero => simp [finSum_zero_size, AwgnFieldToolkit.mul_zero]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.succ), AwgnFieldToolkit.mul_add]

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → F) :
    finSum (fun i => finSum (f i)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum_zero_size]
    exact (finSum_zero (n:=m) (F:=F)).symm
  | succ n ih =>
    simp only [finSum_succ]
    rw [finSum_add, ← ih (fun i j => f i.succ j)]

theorem finSum_lt_one {n : Nat} (f g : Fin n → F) (j : Fin n)
    (h : ∀ i, f i ≤ g i) (hj : f j < g j) : finSum f < finSum g := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum_succ]
    have h0 := h 0
    have hs := finSum_le (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have H : ∀ j : Fin (n+1), f j < g j →
        f 0 + finSum (fun i => f i.succ) < g 0 + finSum (fun i => g i.succ) := by
      intro j
      refine Fin.cases ?_ (fun z => ?_) j
      · intro h0'
        grind
      · intro hz
        have htail := ih (fun i => f i.succ) (fun i => g i.succ) z (fun i => h i.succ) hz
        grind
    exact H j hj

def bilateral {n : Nat} (R : Fin n → Fin n → F) (x y : Fin n → F) : F :=
  dot x (matVec R y)

theorem bilateral_rows {n : Nat} (R : Fin n → Fin n → F) (x y : Fin n → F) :
    bilateral R x y = finSum (fun i => finSum (fun j => R i j * (x i*y j))) := by
  unfold bilateral dot matVec
  congr
  funext i
  rw [← finSum_scale]
  congr
  funext j
  grind

theorem bilateral_symm {n : Nat} (R : Fin n → Fin n → F) (x y : Fin n → F)
    (hs : ∀ i j, R i j=R j i) : bilateral R x y=bilateral R y x := by
  rw [bilateral_rows R x y, bilateral_rows R y x, finSum_swap]
  congr
  funext i
  congr
  funext j
  rw [hs j i, AwgnFieldToolkit.mul_comm (x j) (y i)]

theorem bilateral_linear_left {n : Nat} (R : Fin n → Fin n → F) (x y z : Fin n → F)
    (a b : F) :
    bilateral R (fun i => a*x i+b*y i) z = a*bilateral R x z + b*bilateral R y z := by
  unfold bilateral dot
  rw [← finSum_scale, ← finSum_scale, ← finSum_add]
  congr
  funext i
  grind

theorem bilateral_linear_right {n : Nat} (R : Fin n → Fin n → F) (x y z : Fin n → F)
    (a b : F) (hs : ∀ i j, R i j=R j i) :
    bilateral R z (fun i => a*x i+b*y i) = a*bilateral R z x + b*bilateral R z y := by
  rw [bilateral_symm R z _ hs, bilateral_linear_left]
  rw [bilateral_symm R x z hs, bilateral_symm R y z hs]

theorem quadratic_zero_radical {n : Nat} (R : Fin n → Fin n → F) (x y : Fin n → F)
    (hs : ∀ i j, R i j=R j i)
    (hp : ∀ z, 0 ≤ bilateral R z z) (hx : bilateral R x x=0) :
    bilateral R x y=0 := by
  let a := bilateral R y y
  let b := bilateral R x y
  have ha : 0 ≤ a := hp y
  have hpoly := hp (fun i => (a+1)*x i + (-b)*y i)
  rw [bilateral_linear_left, bilateral_linear_right R x y x (a+1) (-b) hs,
    bilateral_linear_right R x y y (a+1) (-b) hs,
    bilateral_symm R y x hs, hx] at hpoly
  change 0 ≤ (a + 1) * ((a + 1)*0 + -b*b) +
      -b * ((a + 1)*b + -b*a) at hpoly
  have hsq : 0 ≤ b*b := by
    by_cases h : 0 ≤ b
    · exact AwgnFieldToolkit.mul_nonneg h h
    · have h' : 0 ≤ -b := by grind
      have hh := AwgnFieldToolkit.mul_nonneg h' h'
      grind
  have hmul : 0 ≤ a * (b*b) := AwgnFieldToolkit.mul_nonneg ha hsq
  have hz : b*b=0 := by grind
  change b=0
  grind

inductive Walk {n : Nat} (R : Fin n → Fin n → F) (u : Fin n) : Fin n → Prop where
  | zero : Walk R u u
  | step {i j} : Walk R u i → i ≠ j → R i j < 0 → Walk R u j

theorem zero_neighbor {n : Nat} (R : Fin n → Fin n → F) (x : Fin n → F)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0)
    (hx : ∀ i, 0 ≤ x i) (hk : ∀ i, matVec R x i=0)
    (i j : Fin n) (hzero : x i=0) (edge : R i j<0) :
    x j=0 := by
  by_cases h : x j=0
  · exact h
  have hxj : 0 < x j := by have hh := hx j; grind
  have hlo : R i j*x j < 0 := by
    have ha : 0 < -(R i j) := by grind
    have hd := AwgnFieldToolkit.mul_pos ha hxj
    rw [AwgnFieldToolkit.neg_mul] at hd
    grind
  have hnon : ∀ a, R i a*x a ≤ 0 := by
    intro a
    by_cases hq : i=a
    · subst a; rw [hzero, AwgnFieldToolkit.mul_zero]; exact AwgnFieldToolkit.le_refl
    · have ha := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hz i a hq) (hx a)
      rwa [AwgnFieldToolkit.zero_mul] at ha
  have hf := finSum_lt_one (fun a => R i a*x a) (fun _ => 0) j hnon hlo
  rw [finSum_zero] at hf
  have hg := hk i
  change finSum (fun a => R i a * x a)=0 at hg
  grind

theorem nonnegative_kernel_strictly_positive
    {n : Nat} (R : Fin n → Fin n → F) (x : Fin n → F)
    (hz : ∀ i j, i ≠ j → R i j ≤ 0)
    (conn : ∀ i j, Walk R i j)
    (hx : ∀ i, 0 ≤ x i) (hk : ∀ i, matVec R x i=0)
    (hn : ∃ i, x i ≠ 0) : ∀ i, 0 < x i := by
  obtain ⟨j,hj⟩ := hn
  intro i
  have hwalk := conn i j
  have H : ∀ {a}, Walk R i a → x i=0 → x a=0 := by
    intro a W hi
    induction W with
    | zero => exact hi
    | step _ _ edge ih =>
      exact zero_neighbor R x hz hx hk _ _ ih edge
  have hi : x i ≠ 0 := fun h => hj (H hwalk h)
  have hh := hx i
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
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
