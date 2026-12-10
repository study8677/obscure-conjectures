import AWGNIndependentFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum_succ finSum_zero_size)

theorem fixed_orthogonal_map_coordinates {m d : Nat}
    (F : FixedOrthogonalMap d) (X : Fin m→Fin d→R) (q : Fin m→R) :
    F.run (coordinates X q)=coordinates (fun i=>F.run (X i)) q := by
  induction m with
  | zero =>
    have z (Y : Fin 0→Fin d→R) : coordinates Y q=(fun _=>0) := by
      funext j
      unfold coordinates
      rw [finSum_zero_size]
    rw [z,z,fixed_orthogonal_map_zero]
  | succ m ih =>
    have E (Y : Fin (m+1)→Fin d→R) :
        coordinates Y q=vectorMix (Y 0) (coordinates (fun i=>Y i.succ) (fun i=>q i.succ)) (q 0) 1 := by
      funext j
      unfold coordinates vectorMix
      rw [finSum_succ]
      grind
    rw [E,F.mix_preserve,ih]
    have Q := E (fun i=>F.run (X i))
    simpa only using Q.symm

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
