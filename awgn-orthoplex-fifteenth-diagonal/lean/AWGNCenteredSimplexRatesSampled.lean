import AWGNPhysicalCenteredSimplexPacketFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

def CenteredSimplexPhysicalRates.sampled {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {A : Fin a→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {v : CentroidBlock m→Fin d→R} {P : SimplexCompactCovering W W0 Z o good A s K S v id}
    (X : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v P)
    (τ : Nat→Nat) (ts : StrictSteps τ) :
    CenteredSimplexPhysicalRates (fun t=>W (τ t)) W0 (fun t=>Z (τ t)) o good A
      (fun t=>s (τ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr) v (P.rebase τ ts) := by
  let L := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h τ ts
  exact ⟨fun t=>X.w (τ t),fun t=>X.wp (τ t),L _ _ X.wl,
    (fun j=>L _ _ (X.ownMacroL j)),(fun j=>L _ _ (X.macroL j)),(fun i j=>L _ _ (X.rawScaledL i j)),
    (fun i=>L _ _ (X.coarse i)),(fun i=>L _ _ (X.fine i)),(fun i=>L _ _ (X.scaleRoom i))⟩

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
