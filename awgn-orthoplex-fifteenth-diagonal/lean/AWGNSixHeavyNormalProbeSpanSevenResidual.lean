import AWGNFixedOneNormalLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)

theorem six_heavy_with_transverse_probe_spanSevenResidual {n : Nat}
    (W : Fin n→Fin (n+7)→R) (WI : CoordinateIndependent W)
    (E : Fin 6→Fin (n+7)→R) (EI : CoordinateIndependent E)
    (EW : ∀ i j,dot (W i) (E j)=0)
    (x : Fin (n+7)→R) (xp : 0<dot x x) (xW : ∀ i,dot (W i) x=0)
    (xE : ∀ i,dot (E i) x=0)
    (u : Fin (n+7)→R) (uW : ∀ i,dot (W i) u=0)
    (uE : ∀ i,dot (E i) u=0) (ux : dot x u=0) : u=(fun _=>0) := by
  let head := joinVectors W E
  have HI : CoordinateIndependent head := AwgnFieldProjection.independent_orthogonal_join W E WI EI EW
  have J i : dot (head i) x=0 := Fin.addCases (motive:=fun i=>dot (head i) x=0)
    (fun a=>by simpa only [head,joinVectors,Fin.addCases_left] using xW a)
    (fun b=>by simpa only [head,joinVectors,Fin.addCases_right] using xE b) i
  have hU i : dot (head i) u=0 := Fin.addCases (motive:=fun i=>dot (head i) u=0)
    (fun a=>by simpa only [head,joinVectors,Fin.addCases_left] using uW a)
    (fun b=>by simpa only [head,joinVectors,Fin.addCases_right] using uE b) i
  obtain ⟨_,none⟩ := one_extra_reference_for_normal_compression (d:=0) head x HI xp J
  obtain ⟨Q,D,_⟩ := fixed_normal_subspace_dot_compression (d:=0) (joinVectors head (fun _ : Fin 1=>x))
    (AwgnFieldProjection.independent_orthogonal_join _ _ HI (one_row_independent_of_positive x xp) (fun i _=>J i))
  have S := D u u (none u hU ux)
  have Z : dot (Q u) (Q u)=0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_zero_size]
  rw [Z] at S
  exact funext (fun i=>AwgnFieldProjection.dot_self_eq_zero u S.symm i)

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
