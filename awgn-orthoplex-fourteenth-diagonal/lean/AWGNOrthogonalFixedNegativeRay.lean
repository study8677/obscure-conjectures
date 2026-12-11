import AWGNThreeHeavyNormalProbeSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

theorem orthogonal_fixed_negative_ray {n : Nat}
    (W : Fin n→Fin (n+4)→R) (WI : CoordinateIndependent W)
    (E : Fin 3→Fin (n+4)→R) (EI : CoordinateIndependent E)
    (EW : ∀ i j,dot (W i) (E j)=0)
    (d : Fin (n+4)→R) (dp : 0<dot d d)
    (dW : ∀ i,dot (W i) d=0) (dE : ∀ i,dot (E i) d=0)
    (x : Fin (n+4)→R) (xW : ∀ i,dot (W i) x=0) (xE : ∀ i,dot (E i) x=0)
    (xD : dot d x≤0) : ∃ c:R,c≤0 ∧ x=(fun j=>c*d j) := by
  let a := dot d x/dot d d
  have nz : dot d d≠0 := by grind only
  have ea : a*dot d d=dot d x := AwgnFieldToolkit.div_mul_cancel nz
  have an : a≤0 := by
    by_cases H : a≤0
    · exact H
    · have P := AwgnFieldToolkit.mul_pos (show 0<a by grind only) dp
      grind only
  let z := fun j=>x j-a*d j
  have zow i : dot (W i) z=0 := by
    dsimp only [z]
    rw [AwgnFieldProjection.dot_sub,dot_scale_right_real,xW,dW,AwgnFieldToolkit.mul_zero]
    grind only
  have zoe i : dot (E i) z=0 := by
    dsimp only [z]
    rw [AwgnFieldProjection.dot_sub,dot_scale_right_real,xE,dE,AwgnFieldToolkit.mul_zero]
    grind only
  have zd : dot d z=0 := by
    dsimp only [z]
    rw [AwgnFieldProjection.dot_sub,dot_scale_right_real,ea]
    grind only
  have Z := three_heavy_with_transverse_probe_span W WI E EI EW d dp dW dE z zow zoe zd
  refine ⟨a,an,funext (fun j=>?_ )⟩
  have Q := congrFun Z j
  change x j-a*d j=0 at Q
  grind only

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
