import AWGNTwoSimplexesOneRegularRoutes
import AWGNTenthFullSupportClosed
import AWGNSpanningMacroAllCrossScoresFour

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem single_guard_polar_perp_zero {d : Nat} (g x : Fin d→R) (c : Fin 1→R)
    (rep : x=(fun j=> -(coordinates (fun _ : Fin 1=>g) c j))) (orth : dot g x=0) :
    x=(fun _=>0) :=
  vanishes_if_spanning_polar_orthogonal (fun _ : Fin 1=>g) c x rep (fun _=>orth)

set_option maxHeartbeats 9000000 in
theorem two_macro_one_guard_terminal_geometry {m n f a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    (other : SimplexCompactCovering W W0 Z o good A s K S v id)
    (g : Fin d→R) (y : Fin f→Fin d→R)
    (c : Fin (1+f)→Fin 1→R)
    (rep : ∀ i,(Fin.addCases (fun _ : Fin 1=>other.val) y : Fin (1+f)→Fin d→R) i=
      (fun j=> -(coordinates (fun _ : Fin 1=>g) (c i) j)))
    (guardPerp : dot g other.val=0) (receiverPerp : ∀ i,dot g (y i)=0) :
    other.val=(fun _=>0) ∧ (∀ i,y i=(fun _=>0)) ∧ other.weight=1 := by
  have b0 : other.val=(fun _=>0) := single_guard_polar_perp_zero g other.val
    (c (Fin.castAdd f 0)) (by simpa only [Fin.addCases_left] using rep (Fin.castAdd f 0)) guardPerp
  have y0 i : y i=(fun _=>0) := single_guard_polar_perp_zero g (y i)
    (c (Fin.natAdd 1 i)) (by simpa only [Fin.addCases_right] using rep (Fin.natAdd 1 i)) (receiverPerp i)
  have M := other.mass
  rw [b0] at M
  have H : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
  rw [H,AwgnFieldToolkit.add_zero] at M
  exact ⟨b0,y0,M⟩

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
