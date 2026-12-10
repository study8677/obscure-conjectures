import OrderedFieldTensorSum

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def outer {b d : Nat} (g : Fin b→F) (v : Fin d→F) : Fin b→Fin d→F :=
  fun i j=>g i*v j

def tensorDot {b d : Nat} (a c : Fin b→Fin d→F) : F :=
  finSum (fun i=>dot (a i) (c i))

theorem outer_dot {b d : Nat} (g h : Fin b→F) (x y : Fin d→F) :
    tensorDot (outer g x) (outer h y)=dot g h*dot x y := by
  unfold tensorDot
  have E : ∀ i, dot (outer g x i) (outer h y i) = (g i*h i)*dot x y := by
    intro i
    unfold dot outer
    rw [←finSum_scale]
    congr
    funext j
    grind
  rw [show (fun i=>dot (outer g x i) (outer h y i)) =
    fun i=>(g i*h i)*dot x y from funext E]
  have E' : (fun i=>(g i*h i)*dot x y) = fun i=>dot x y*(g i*h i) := by
    funext i
    exact AwgnFieldToolkit.mul_comm _ _
  rw [E',finSum_scale]
  change dot x y*dot g h=dot g h*dot x y
  exact AwgnFieldToolkit.mul_comm _ _

def tensorGroupSum {b d : Nat} (L : List (Fin b→Fin d→F)) : Fin b→Fin d→F :=
  fun i=>groupSum (L.map (fun v=>v i))

def tensorRowSum {b d : Nat} (z : Fin b→Fin d→F) : List (Fin b→Fin d→F)→F
  | [] => 0
  | v::L => tensorDot z v+tensorRowSum z L

def tensorPairSum {b d : Nat} : List (Fin b→Fin d→F)→F
  | [] => 0
  | v::L => tensorRowSum v L+tensorPairSum L

theorem tensor_row_as_rows {b d : Nat} (z : Fin b→Fin d→F) (L : List (Fin b→Fin d→F)) :
    tensorRowSum z L=finSum (fun i=>rowDotSum (z i) (L.map (fun v=>v i))) := by
  induction L with
  | nil => simp [tensorRowSum,rowDotSum,finSum_zero]
  | cons v L ih =>
    simp only [tensorRowSum,tensorDot,List.map_cons,rowDotSum]
    rw [ih,finSum_add]

theorem tensor_pairs_as_rows {b d : Nat} (L : List (Fin b→Fin d→F)) :
    tensorPairSum L=finSum (fun i=>groupPairs (L.map (fun v=>v i))) := by
  induction L with
  | nil => simp [tensorPairSum,groupPairs,finSum_zero]
  | cons v L ih =>
    simp only [tensorPairSum,List.map_cons,groupPairs]
    rw [tensor_row_as_rows,ih,finSum_add]

theorem tensor_cross_nonpositive {b d : Nat} (L : List (Fin b→Fin d→F))
    (h : ∀ i j, tensorGroupSum L i j=0) : tensorPairSum L≤0 := by
  rw [tensor_pairs_as_rows]
  exact finSum_nonpos _ (fun i=>cross_tensor_sum_nonpositive _ (h i))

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
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
