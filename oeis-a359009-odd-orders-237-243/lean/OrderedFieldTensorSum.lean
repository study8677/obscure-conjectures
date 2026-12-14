import OrderedFieldGram

namespace AwgnFieldProjection

noncomputable section
open Classical
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def groupSum {n : Nat} : List (Fin n → F) → (Fin n → F)
  | [] => fun _ => 0
  | a::L => fun i => a i + groupSum L i

def groupDiag {n : Nat} : List (Fin n → F) → F
  | [] => 0
  | a::L => dot a a + groupDiag L

def rowDotSum {n : Nat} (a : Fin n → F) : List (Fin n → F) → F
  | [] => 0
  | z::L => dot a z + rowDotSum a L

def groupPairs {n : Nat} : List (Fin n → F) → F
  | [] => 0
  | a::L => rowDotSum a L + groupPairs L

theorem dot_comm {n : Nat} (x y : Fin n → F) : dot x y=dot y x := by
  unfold dot
  congr
  funext i
  exact AwgnFieldToolkit.mul_comm (x i) (y i)

theorem dot_add_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun i=>y i+z i)=dot x y+dot x z := by
  unfold dot
  rw [← finSum_add]
  congr
  funext i
  exact AwgnFieldToolkit.mul_add (x i) (y i) (z i)

theorem dot_self_nonneg {n : Nat} (a : Fin n → F) : 0 ≤ dot a a := by
  unfold dot
  apply finSum_nonneg
  intro i
  by_cases h : 0≤a i
  · exact AwgnFieldToolkit.mul_nonneg h h
  · have h0 : 0≤ -(a i) := by grind
    have H := AwgnFieldToolkit.mul_nonneg h0 h0
    grind

theorem rowDotSum_correct {n : Nat} (a : Fin n → F) (L : List (Fin n → F)) :
    dot a (groupSum L) = rowDotSum a L := by
  induction L with
  | nil => simp [groupSum,rowDotSum,dot,AwgnFieldToolkit.mul_zero,finSum_zero]
  | cons x L ih =>
    simp only [groupSum,rowDotSum,dot_add_right]
    rw [ih]

theorem groupDiag_nonneg {n : Nat} (L : List (Fin n→F)) : 0≤groupDiag L := by
  induction L with
  | nil => exact AwgnFieldToolkit.le_refl
  | cons x L ih =>
    have H := dot_self_nonneg x
    simp only [groupDiag]
    grind

theorem group_square_sum {n : Nat} (L : List (Fin n → F)) :
    dot (groupSum L) (groupSum L) = groupDiag L + 2*groupPairs L := by
  induction L with
  | nil => simp [groupSum,groupDiag,groupPairs,dot,AwgnFieldToolkit.mul_zero,finSum_zero] <;> grind
  | cons x L ih =>
    let v := groupSum L
    have H : dot (fun i => x i+v i) (fun i => x i+v i) =
        dot x x + dot v x + (dot x v + dot v v) := by
      rw [dot_add_right, dot_comm (fun i => x i+v i) x, dot_comm (fun i => x i+v i) v,
        dot_add_right, dot_add_right, dot_comm x v]
    simp only [groupSum,groupDiag,groupPairs]
    change dot (fun i => x i+v i) (fun i => x i+v i) =
        dot x x + groupDiag L + 2 * (rowDotSum x L + groupPairs L)
    rw [H, dot_comm v x]
    change dot v v = _ at ih
    rw [ih]
    have T : dot x v = rowDotSum x L := rowDotSum_correct x L
    rw [T]
    grind

theorem cross_tensor_sum_nonpositive {n : Nat} (L : List (Fin n → F))
    (h : ∀ i, groupSum L i = 0) : groupPairs L ≤ 0 := by
  have H := group_square_sum L
  have Hd := groupDiag_nonneg L
  have e : groupSum L = fun _ => 0 := funext h
  rw [e] at H
  simp [dot,AwgnFieldToolkit.mul_zero,finSum_zero] at H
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
