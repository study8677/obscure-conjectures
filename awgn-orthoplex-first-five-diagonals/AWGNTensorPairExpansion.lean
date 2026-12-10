import OrderedFieldOuterTensor
import AWGNAffineCentroid

namespace AwgnCompletion
open AwgnFieldProjection (tensorDot tensorGroupSum tensorRowSum tensorPairSum dot dot_comm
  finSum finSum_add finSum_zero groupSum dot_add_right dot_zero_right)
local notation "R" => RatCompletion

theorem tensor_dot_symm {b d : Nat} (z w : Fin b→Fin d→R) :
    tensorDot z w=tensorDot w z := by
  unfold tensorDot
  congr
  funext i
  exact dot_comm _ _

theorem tensor_dot_add_right {b d : Nat} (z w u : Fin b→Fin d→R) :
    tensorDot z (fun i j=>w i j+u i j)=tensorDot z w+tensorDot z u := by
  unfold tensorDot
  simp only [dot_add_right]
  rw [finSum_add]

theorem tensor_dot_add_left {b d : Nat} (z w u : Fin b→Fin d→R) :
    tensorDot (fun i j=>z i j+w i j) u=tensorDot z u+tensorDot w u := by
  rw [tensor_dot_symm,tensor_dot_add_right,tensor_dot_symm u z,tensor_dot_symm u w]

theorem tensor_dot_zero_right {b d : Nat} (z : Fin b→Fin d→R) :
    tensorDot z (fun _ _=>0)=0 := by simp [tensorDot,dot_zero_right,finSum_zero]

theorem tensor_group_sum_cons {b d : Nat} (x : Fin b→Fin d→R) (L : List (Fin b→Fin d→R)) :
    tensorGroupSum (x::L)=fun i j=>x i j+tensorGroupSum L i j := by
  funext i j
  rfl

theorem tensor_dot_rows_expand {b d : Nat} (z : Fin b→Fin d→R) (L : List (Fin b→Fin d→R)) :
    tensorDot z (tensorGroupSum L)=tensorRowSum z L := by
  induction L with
  | nil => exact tensor_dot_zero_right z
  | cons x L ih => rw [tensor_group_sum_cons,tensor_dot_add_right,ih]; rfl

noncomputable def tensorCartSum {b d : Nat} (L K : List (Fin b→Fin d→R)) : R :=
  L.foldr (fun z acc=>tensorRowSum z K+acc) 0

theorem tensor_dot_cartesian_expand {b d : Nat} (L K : List (Fin b→Fin d→R)) :
    tensorDot (tensorGroupSum L) (tensorGroupSum K)=tensorCartSum L K := by
  induction L with
  | nil =>
    rw [tensor_dot_symm]
    exact tensor_dot_zero_right (tensorGroupSum K)
  | cons z L ih =>
    rw [tensor_group_sum_cons,tensor_dot_add_left,ih,tensor_dot_rows_expand]
    rfl

noncomputable def tensorGroupCross {b d : Nat} (L : List (List (Fin b→Fin d→R))) : R :=
  match L with
  | [] => 0
  | G::K => K.foldr (fun H acc=>tensorCartSum G H+acc) 0+tensorGroupCross K

theorem tensor_group_cross_expand {b d : Nat} (L : List (List (Fin b→Fin d→R))) :
    tensorPairSum (L.map tensorGroupSum)=tensorGroupCross L := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [List.map_cons,tensorPairSum,tensorGroupCross,ih]
    congr 1
    clear ih
    induction L with
    | nil => rfl
    | cons H L h =>
      simp only [List.map_cons,tensorRowSum,List.foldr_cons]
      rw [tensor_dot_cartesian_expand,h]

theorem tensor_group_cross_nonpositive {b d : Nat} (L : List (List (Fin b→Fin d→R)))
    (h : ∀ i j,tensorGroupSum (L.map tensorGroupSum) i j=0) :
    tensorGroupCross L≤0 := by
  rw [←tensor_group_cross_expand]
  exact AwgnFieldProjection.tensor_cross_nonpositive _ h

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
