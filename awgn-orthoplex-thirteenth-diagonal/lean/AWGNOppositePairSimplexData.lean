import AWGNPhysicalSimplexOwnerCompactCrossPacket
import AWGNPhysicalPairSingletonBalanceSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot finSum)
open AwgnFieldToolkit (mul_pos div_mul_cancel)

theorem opposite_pair_positive_simplex_data {d : Nat}
    (X : Fin 2→Fin d→R) (c : R) (cp : 0<c) (q : 0<dot (X 0) (X 0))
    (opp : ∀ j,X 1 j= -(c*X 0 j)) :
    ∃ l : Fin 2→R,(∀ i,0<l i) ∧ finSum l=1 ∧ coordinates X l=(fun _=>0) ∧
      ∀ a : Fin 2→R,finSum a=0→coordinates X a=(fun _=>0)→∀ j,a j=0 := by
  let l : Fin 2→R := Fin.cases (c/(1+c)) (fun _ : Fin 1=>1/(1+c))
  have h : 0<1+c := by grind only
  have dn : 1+c≠0 := by grind only
  have L0 : 0<c/(1+c) := (dual_positive_quantities_nonzero _ _ cp h).2.2.2
  have L1 : 0<(1:R)/(1+c) := inverse_positive_of_positive _ h
  have sum2 (a : Fin 2→R) : finSum a=a 0+a 1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have sm (a : Fin 2→R) j : coordinates X a j=a 0*X 0 j+a 1*X 1 j := by
    unfold coordinates
    rw [sum2]
  have C := div_mul_cancel (a:=c) dn
  have D := div_mul_cancel (a:=1) dn
  refine ⟨l,fun i=>Fin.cases L0 (fun _=>L1) i,?_,?_,fun a hs hz=>?_⟩
  · rw [sum2]
    change c/(1+c)+(1:R)/(1+c)=1
    grind only
  · funext j
    rw [sm,opp]
    change c/(1+c)*X 0 j+(1:R)/(1+c)* -(c*X 0 j)=0
    grind only
  · rw [sum2] at hs
    have ex : coordinates X a=(fun j=>(a 0-c*a 1)*X 0 j) := by
      funext j
      rw [sm,opp]
      grind only
    have T := congrArg (fun x:Fin d→R=>dot x (X 0)) (ex.symm.trans hz)
    rw [dot_scale_left_real,AwgnFieldProjection.dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right] at T
    have V := div_mul_cancel (a:=1) (show dot (X 0) (X 0)≠0 by grind only)
    have F := congrArg (fun z:R=>z*(1/dot (X 0) (X 0))) T
    have c0 : a 0-c*a 1=0 := by grind only
    have J := congrArg (fun z:R=>z*(1/(1+c))) (show (1+c)*a 1=0 by grind only)
    have E1 : a 1=0 := by grind only
    have E0 : a 0=0 := by grind only
    intro j
    refine Fin.cases E0 (fun i=>?_) j
    have E : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have H:=i.isLt;omega)
    rwa [E]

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
