import AWGNEighthRegularSpanningSelector
import AWGNSeventhRegularTripleClosure
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

theorem full_normal_negative_span_cast {h b d : Nat} (eq : h+b=d)
    (G : Fin h→Fin d→R) (D : Fin b→Fin d→R) (GI : CoordinateIndependent G) (DI : CoordinateIndependent D)
    (GD : ∀ i j,dot (G i) (D j)=0) (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (x : Fin d→R) (xG : ∀ i,dot (G i) x=0) (xP : ∀ i,dot (D i) x≤0) :
    ∃ c : Fin b→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates D c j)) := by
  let G' := fun i (a : Fin (h+b))=>G i (Fin.cast eq a)
  let D' := fun i (a : Fin (h+b))=>D i (Fin.cast eq a)
  let x' := fun a : Fin (h+b)=>x (Fin.cast eq a)
  obtain ⟨α,α0,rep,_⟩ := ambient_full_polar_negative_cone G' (independent_coordinate_cast eq G GI)
    D' (independent_coordinate_cast eq D DI) (fun i j=>(dot_cast_family eq _ _).trans (GD i j))
    (fun i j ne=>by rw [show dot (D' i) (D' j)=dot (D i) (D j) from dot_cast_family eq _ _];exact off _ _ ne)
    x' (fun i=>(dot_cast_family eq _ _).trans (xG i))
    (fun i=>by rw [show dot (D' i) x'=dot (D i) x from dot_cast_family eq _ _];exact xP i)
  refine ⟨α,α0,funext (fun i=>?_ )⟩
  have H := congrFun rep (Fin.cast eq.symm i)
  have he : Fin.cast eq (Fin.cast eq.symm i)=i := Fin.ext rfl
  change x (Fin.cast eq (Fin.cast eq.symm i))=
    -(AwgnFieldProjection.finSum (fun k=>α k*D k (Fin.cast eq (Fin.cast eq.symm i)))) at H
  rw [he] at H
  exact H
end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
