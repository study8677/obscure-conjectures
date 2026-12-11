import AWGNPhysicalCenteredSimplexPacketFive
import AWGNPhysicalSimplexFullNormalizer
import AWGNPhysicalPairFullDensityRoom
import AWGNPhysicalDualPairNormalizer
import AWGNSimplexCoveringPairAdapterFiveSixResidual
import AWGNStableThreeReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum dot)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 8500000 in
theorem physical_divergent_pair_centered_rates_fiveSixResidual {m n : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (v : CentroidBlock m→Fin (n+6)→R) (p : PairCoveringCompactOnFiveSixResidual W W0 Z o good A s K S v id)
    (wz : p.weight=0) (c : R) (cp : 0<c)
    (opp : ∀ j,v (A 1) j= -(c*v (A 0) j)) (ep : 0<dot (v (A 0)) (v (A 0))) :
    let I := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    (∀ i j,RealConverges (fun t=>I t i*Z t (A i) j) (v (A i) j)) →
    Nonempty (CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v
      (simplex_covering_from_opposite_pair_fiveSixResidual p c opp)) := by
  intro I vl
  let pk := simplex_covering_from_opposite_pair_fiveSixResidual p c opp
  let P := fun t=>orthogonalResidual (fun j=>W t (p.p j)) (p.h t)
    (coordinates (fun i=>Z t (A i)) (p.α t))
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have wp t : 0<w t := compact_weight_positive _ _
  have wz' : pk.weight=0 := wz
  have mNZ : ∃ j,p.val j≠0 := physical_covering_val_nonzero_of_weight_zero pk wz'
  obtain ⟨mL,aL,fine,_⟩ := physical_opposite_pair_full_density_room W W0 WL Z o good s K H Q S G fr
    A ag p.p p.h p.α p.ap p.am w wp (fun i=>v (A i)) p.val mNZ p.Wval c cp opp ep p.side p.sideL vl p.valL p.sideOrth
  have full := physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr
    A ag p.p p.h p.α p.ap p.am w wp (fun i=>v (A i)) p.val mNZ p.Wval c cp opp ep p.side p.sideL vl p.valL p.sideOrth
  exact ⟨⟨w,wp,p.weightL,p.valL,mL,aL,convex_inverse_fine_to_coarse_room I p.α w wp p.ap p.am fine,fine,full.2.2.1⟩⟩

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
