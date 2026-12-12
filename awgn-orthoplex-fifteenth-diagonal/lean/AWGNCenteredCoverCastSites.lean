import AWGNPhysicalCenteredSimplexPacketFive

namespace AwgnCompletion
local notation "R" => RatCompletion

def SimplexCompactCovering.castSites {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (P : SimplexCompactCovering W W0 Z o good A s K S v id) (e : a=b) :
    SimplexCompactCovering W W0 Z o good (fun i : Fin b=>A (Fin.cast e.symm i)) s K S v id := by
  subst b
  exact P

theorem SimplexCompactCovering.castSites_val {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (P : SimplexCompactCovering W W0 Z o good A s K S v id) (e : a=b) : (P.castSites e).val=P.val := by
  subst b
  rfl

theorem SimplexCompactCovering.castSites_weight {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (P : SimplexCompactCovering W W0 Z o good A s K S v id) (e : a=b) : (P.castSites e).weight=P.weight := by
  subst b
  rfl

def CenteredSimplexPhysicalRates.castSites {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    {P : SimplexCompactCovering W W0 Z o good A s K S v id}
    (C : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v P) (e : a=b) :
    CenteredSimplexPhysicalRates W W0 Z o good (fun i : Fin b=>A (Fin.cast e.symm i)) s K H Q S G fr v (P.castSites e) := by
  subst b
  exact C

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
