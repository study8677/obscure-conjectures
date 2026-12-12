import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent)

theorem contained_full_circuit_reindex {a N d : Nat}
    (V : Fin N→Fin d→R) (I T : Fin (a+1)→Fin N) (Ii : Function.Injective I)
    (contained : ∀ i,∃ j,T j=I i)
    (w : Fin (a+1)→R) (wp : ∀ i,0<w i)
    (wz : coordinates (fun i=>V (I i)) w=(fun _=>0))
    (base : ∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) :
    (∀ j,∃ i,I i=T j) ∧
      ∃ c : Fin (a+1)→R,(∀ i,0<c i) ∧
        coordinates (fun i=>V (T i)) c=(fun _=>0) ∧
        CoordinateIndependent (fun j : Fin a=>V (T j.succ)) := by
  let p i := Classical.choose (contained i)
  have px i : T (p i)=I i := Classical.choose_spec (contained i)
  have pi : Function.Injective p := fun i j e=>Ii ((px i).symm.trans ((congrArg T e).trans (px j)))
  have ps := fin_self_injection_surjective p pi
  let q j := Classical.choose (ps j)
  have qp j : p (q j)=j := Classical.choose_spec (ps j)
  have qi : Function.Injective q := fun i j e=>(qp i).symm.trans ((congrArg p e).trans (qp j))
  have eq j : I (q j)=T j := (px (q j)).symm.trans (congrArg T (qp j))
  refine ⟨fun j=>⟨q j,eq j⟩,?_⟩
  simpa only [eq] using positive_circuit_reindex (fun i=>V (I i)) w wp wz base q qi

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
