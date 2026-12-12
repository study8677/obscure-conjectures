import AWGNActivatedExteriorGuardAdvance
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem advance_original_with_exterior_guard_aggregate_six {m n a h b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (pc : SimplexCompactCovering W W0 Z o good A s K S v id)
    (az : ∀ j,ω (A j)=0) (q : Fin a→R) (qp : ∀ i,0<q i)
    (qz : coordinates (fun i=>v (A i)) q=(fun _=>0))
    (p0 : pc.weight=0) (rate : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pc)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (j₀ : Fin a) (ix : Fin h→Fin a)
    (D : Fin b→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j,D i≠A j) (di : Function.Injective D)
    (EI : CoordinateIndependent (joinVectors (fun i=>v (A (ix i))) (fun i=>v (D i))))
    (γ : Fin b→R) (γp : ∀ i,0<γ i)
    (opp : pc.val=(fun j=> -(coordinates (fun k=>v (D k)) γ j)))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ δ : Nat→Nat, StrictSteps δ ∧
      ∃ L' : ActivatedSimplexGuards W Z o good s K H Q S G fr
        (Fin.addCases A D) (joinVectors (fun i=>v (A (ix i))) (fun j=>v (D j))),
      (∀ t,L'.σ t=τ (δ t)) ∧
      ExteriorProbeHistory fr W0 ω v L'.σ (Fin.addCases A D)
        (joinVectors (fun i=>v (A (ix i))) (fun j=>v (D j))) := by
  let Lτ := fun (U : Nat→R) (a : R) (h : RealConverges U a)=>limit_along_strict_steps U a h τ ts
  let frame := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let E := joinVectors (fun i=>v (A (ix i))) (fun j=>v (D j))
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have orth D (dm : good D) i : dot (W0 i) (v D)=0 := geom.2.1 D dm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D dm) i
  have ew i j : dot (W0 i) (E j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (E j)=0)
      (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using orth _ (ag (ix j)) i)
      (fun j=>by simpa only [E,joinVectors,Fin.addCases_right] using orth _ (dg j) i) j
  have inj : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A D) :=
    fin_join_injective_disjoint A D ai di (fun a b=>Ne.symm (da b a))
  obtain ⟨N⟩ := physical_simplex_first_regular_activation (fun t=>W (τ t)) W0 geom.1 (fun i j=>Lτ _ _ (WL i j))
    (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G frame K0 (fun t=>sp (τ t))
    A D ag dg inj v (pc.rebase τ ts) p0 (rate.along τ ts) j₀ ix γ γp opp EI ew
    (fun i j=>Lτ _ _ (iv _ (dg i) j)) (fun i=>Lτ _ _ (dz i ▸ iw _ (dg i))) da
  let L' := N.unbaseSixResidual (fr:=fr) τ ts
  let sponsor := (HistoricalGuardSponsor.ofCover pc ag sp (coordinates (fun i=>v (D i)) γ)
    1 (by grind only) p0 (by simpa only [Lean.Grind.Semiring.one_mul] using opp)).along τ ts
  have old : ExteriorProbeHistory fr W0 ω v τ A (fun i=>v (A (ix i))) :=
    ExteriorProbeHistory.ofPositiveCore A ag az q qp qz ix
  have ext : ExteriorProbeHistory fr W0 ω v (fun t=>τ (N.σ t)) (Fin.addCases A D) E := ExteriorProbeHistory.along (ExteriorProbeHistory.appendSponsoredAggregate old D dg dz γ γp sponsor (fun i=>⟨i,rfl⟩) sp) N.σ N.ss
  exact ⟨N.σ,N.ss,L',fun _=>rfl,ext⟩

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
