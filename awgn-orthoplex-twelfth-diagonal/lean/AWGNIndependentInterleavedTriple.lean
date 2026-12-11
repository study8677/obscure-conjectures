import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

theorem independent_interleaved_triple {d : Nat} (q v e : Fin d→R)
    (hq : CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>e)))
    (vp : 0<dot v v) (vq : dot v q=0) (ve : dot v e=0) :
    CoordinateIndependent (Fin.cases q (Fin.cases v (fun _ : Fin 1=>e))) := by
  let V : Fin 3→Fin d→R := Fin.cases q (Fin.cases v (fun _ : Fin 1=>e))
  intro c c0
  have X : coordinates V c=(fun _=>0) := funext c0
  have Z : dot v (coordinates V c)=0 := by rw [X,AwgnFieldProjection.dot_zero_right]
  rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
  change c 0*dot v q+(c 1*dot v v+c 2*dot v e)=0 at Z
  rw [vq,ve] at Z
  have c1 : c 1=0 := by grind only
  let u : Fin 2→R := Fin.cases (c 0) (fun _=>c 2)
  have U j : coordinates (Fin.cases q (fun _ : Fin 1=>e)) u j=0 := by
    rw [awgn_coordinates_two]
    have H := c0 j
    change coordinates V c j=0 at H
    rw [awgn_coordinates_three] at H
    change c 0*q j+c 1*v j+c 2*e j=0 at H
    rw [c1,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
    exact H
  have proof := hq u U
  exact Fin.cases (motive:=fun i=>c i=0) (proof 0)
    (Fin.cases (motive:=fun i=>c i.succ=0) c1 (fun i=>by rw [Subsingleton.elim i 0];exact proof 1))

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
