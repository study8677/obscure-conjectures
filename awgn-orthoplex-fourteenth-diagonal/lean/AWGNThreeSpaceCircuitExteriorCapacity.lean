import AWGNFiveThreeSpaceCircuitRestrict

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent joinVectors)

theorem three_space_circuit_exterior_capacity {n a b r q : Nat}
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (V : Fin q→Fin (n+7)→R) (NV : ∀ i j,dot (N i) (V j)=0)
    (G : Fin r→Fin (n+7)→R) (Gi : CoordinateIndependent G)
    (NG : ∀ i j,dot (N i) (G j)=0)
    (I : Fin (a+1)→Fin q)
    (vi : CoordinateIndependent (fun i=>V (I (omitFamilyIndex 0 i))))
    (J : Fin b→Fin r) (Ji : Function.Injective J)
    (ort : ∀ i j,dot (V (I i)) (G (J j))=0) :
    a+b≤3 := by
  let T := fun a=>V (I (omitFamilyIndex 0 a))
  let P := joinVectors N T
  have Pi : CoordinateIndependent P :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ni vi (fun a b=>NV a _)
  have Pj a b : dot (P a) (G (J b))=0 :=
    Fin.addCases (motive:=fun a=>dot (P a) (G (J b))=0)
      (fun a=>by simpa only [P,joinVectors,Fin.addCases_left] using NG a (J b))
      (fun a=>by simpa only [P,joinVectors,Fin.addCases_right,T] using ort (omitFamilyIndex 0 a) b) a
  have gj := independent_injective_owner_subframe G Gi J Ji
  have dim := AwgnFieldProjection.ambient_dimension_bound _
    (AwgnFieldProjection.independent_orthogonal_join P (fun a=>G (J a)) Pi gj Pj)
  omega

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
