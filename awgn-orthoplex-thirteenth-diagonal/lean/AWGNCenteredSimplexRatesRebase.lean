import AWGNPhysicalCenteredSimplexPacketFive
import AWGNFourInteriorPhysicalUtilities

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

def CenteredSimplexPhysicalRates.along {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {v : CentroidBlock m→Fin d→R} {pk : SimplexCompactCovering W W0 Z o good A s K S v id}
    (p : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pk)
    (σ : Nat→Nat) (ss : StrictSteps σ) :
    CenteredSimplexPhysicalRates (fun t=>W (σ t)) W0 (fun t=>Z (σ t)) o good A
      (fun t=>s (σ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr) v (pk.rebase σ ss) := by
  let L := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h σ ss
  exact ⟨(fun t=>p.w (σ t)),(fun t=>p.wp (σ t)),L _ _ p.wl,
    (fun j=>L _ _ (p.ownMacroL j)),(fun j=>L _ _ (p.macroL j)),
    (fun i j=>L _ _ (p.rawScaledL i j)),(fun i=>L _ _ (p.coarse i)),
    (fun i=>L _ _ (p.fine i)),(fun i=>L _ _ (p.scaleRoom i))⟩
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
