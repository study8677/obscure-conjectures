import AWGNMixedPairThreeSpaceShortTriangle
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

theorem positive_triangle_coefficients {n : Nat} (V : Fin 3→Fin n→R)
    (w : Fin 3→R) (wp : ∀ i,0<w i) (wz : coordinates V w=(fun _=>0)) :
    ∃ r u : R,0<r ∧ 0<u ∧ ∀ t,V 0 t+r*V 1 t+u*V 2 t=0 := by
  let r := w 1/w 0
  let u := w 2/w 0
  refine ⟨r,u,(dual_positive_quantities_nonzero _ _ (wp 1) (wp 0)).2.2.2,
    (dual_positive_quantities_nonzero _ _ (wp 2) (wp 0)).2.2.2,?_⟩
  intro t
  have h := congrFun wz t
  change finSum (fun j=>w j*V j t)=0 at h
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
  change w 0*V 0 t+(w 1*V 1 t+w 2*V 2 t)=0 at h
  have nz : w 0≠0 := by have z := wp 0;grind only
  have e0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
  have e1 := AwgnFieldToolkit.div_mul_cancel (a:=w 1) nz
  have e2 := AwgnFieldToolkit.div_mul_cancel (a:=w 2) nz
  have eq := congrArg (fun x:R=>x*(1/w 0)) h
  dsimp only [r,u]
  grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
