import AWGNTenthLowVariableSimplexLabelsSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (countSites VectorBlock)

private theorem fin_three_enum (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have b := i.isLt
  by_cases p : i.val=0
  · exact Or.inl (Fin.ext p)
  · by_cases q : i.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by change i.val=2;omega)))

set_option maxHeartbeats 8000000 in
theorem three_block_tails_count_six (S : List (VectorBlock R 6)) (hq : S.length=3)
    (spos : ∀ B∈S,0<B.count) (i j l : Fin S.length) (ij : i≠j) (il : i≠l) (jl : j≠l) :
    ((S.get i).count-1)+((S.get j).count-1)+((S.get l).count-1)=countSites S-3 := by
  match S with
  | [X,Y,Z] =>
    have hx := spos X List.mem_cons_self
    have hy := spos Y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz := spos Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have g0 : ([X,Y,Z] : List (VectorBlock R 6)).get 0=X := rfl
    have g1 : ([X,Y,Z] : List (VectorBlock R 6)).get 1=Y := rfl
    have g2 : ([X,Y,Z] : List (VectorBlock R 6)).get 2=Z := rfl
    change Fin 3 at i j l
    rcases fin_three_enum i with rfl|rfl|rfl <;> rcases fin_three_enum j with rfl|rfl|rfl <;> rcases fin_three_enum l with rfl|rfl|rfl
    all_goals first | exact (ij rfl).elim | exact (il rfl).elim | exact (jl rfl).elim | skip
    all_goals simp only [g0,g1,g2,countSites] <;> omega
  | [] => cases hq
  | [_] => cases hq
  | [_,_] => cases hq
  | _::_::_::_::_ => simp only [List.length_cons] at hq; omega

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
