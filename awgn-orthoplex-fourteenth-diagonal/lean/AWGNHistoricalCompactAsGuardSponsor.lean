import AWGNPreparedGuardSponsorRay
import AWGNPhysicalCompactTraceSponsor

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

noncomputable def HistoricalCompactOn.asGuardSponsor {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn act W0 ω v σ)
    (ag : ∀ i,good (A i)) (D : Fin d→R) (c : R) (cp : 0<c)
    (z : P.weight=0) (eq : P.val=(fun j=> -(c*D j))) :
    HistoricalGuardSponsor (fun t=>W (act.σ (σ t))) (fun t=>Z (act.σ (σ t))) o good
      (fun t=>s (act.σ (σ t))) K S D :=
  HistoricalGuardSponsor.ofPreparedRay P.block ag (fun t i=>le_of_lt (act.tp (σ t) i))
    (fun t=>act.tm (σ t)) _ (fun _=>le_of_lt (compact_weight_positive _ _)) (z ▸ P.limW)
    D c cp P.val eq P.limV

@[simp] theorem HistoricalCompactOn.asGuardSponsor_atoms {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn act W0 ω v σ)
    (ag : ∀ i,good (A i)) (D : Fin d→R) (c : R) (cp : 0<c)
    (z : P.weight=0) (eq : P.val=(fun j=> -(c*D j))) :
    (P.asGuardSponsor ag D c cp z eq).atoms = A := rfl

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
