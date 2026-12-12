import AWGNPairCoveringSynchronizationUniversalResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

def PairCoveringCompactOnUniversalResidual.rebase {m n zdim : Nat}
    {W : Nat→Fin n→Fin (n+zdim)→R} {W0 : Fin n→Fin (n+zdim)→R}
    {Z : Nat→CentroidBlock m→Fin (n+zdim)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+zdim)→R}
    {σ : Nat→Nat} (Pkt : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v σ)
    (τ : Nat→Nat) (ts : StrictSteps τ) :
    PairCoveringCompactOnUniversalResidual (fun t=>W (σ (τ t))) W0 (fun t=>Z (σ (τ t))) o good A
      (fun t=>s (σ (τ t))) K S v id := by
  let L := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h τ ts
  exact ⟨Pkt.r,Pkt.p,Pkt.loc,Pkt.po,Pkt.cover,(fun t=>Pkt.h (τ t)),(fun t=>Pkt.α (τ t)),(fun t=>Pkt.ap (τ t)),
      (fun t=>Pkt.am (τ t)),(fun t=>Pkt.major (τ t)),(fun t=>Pkt.major0 (τ t)),(fun t=>Pkt.majorN (τ t)),
      L _ _ Pkt.majorL,(fun t=>Pkt.e (τ t)),(fun t=>Pkt.b (τ t)),(fun t=>Pkt.coef (τ t)),(fun t=>Pkt.e0 (τ t)),
      L _ _ Pkt.eL,(fun t=>Pkt.b0 (τ t)),L _ _ Pkt.bL,(fun t=>Pkt.coef0 (τ t)),L _ _ Pkt.coefL,(fun t=>Pkt.budget (τ t)),
      (fun t=>Pkt.ext (τ t)),(fun t=>Pkt.axis (τ t)),(fun t=>Pkt.side (τ t)),(fun t=>Pkt.sideOrth (τ t)),(fun j=>L _ _ (Pkt.sideL j)),
      Pkt.weight,Pkt.val,Pkt.weight0,L _ _ Pkt.weightL,(fun j=>L _ _ (Pkt.valL j)),Pkt.mass,Pkt.Wval,Pkt.Aval⟩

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
