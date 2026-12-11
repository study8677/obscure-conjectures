import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNInitialSimplexProbeCalibration
import AWGNActivatedSimplexHeadRetunePreservesHistory
import AWGNCenteredSimplexRatesRebase
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem generic_prepared_history_and_centered_opposed_retune_six {m n a b h : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A) (ix : Fin a)
    (E : Fin h→Fin (n+6)→R)
    (τA : Nat→Nat) (ssA : StrictSteps τA)
    (θA : Nat→Fin a→R) (θAp : ∀ t i,0<θA t i) (θAm : ∀ t,finSum (θA t)=1)
    (rateA : ∀ i j,RealConverges (fun t=>s (τA t)*s (τA t)*
      zeroSelfDeficit (fun l=>Z (τA t) (A l)) K i j*θA t j/θA t i) 0)
    (g₀ : Nat→R) (g₀p : ∀ t,0<g₀ t)
    (smallA : ∀ j,RealConverges (fun t=>g₀ t*orthogonalResidual (W (τA t)) (fr.2.2.2.2.2.2.2.1 (τA t))
      (coordinates (fun u=>Z (τA t) (A u)) (θA t)) j) 0)
    (srA : ∀ j,RealConverges (fun t=>s (τA t)/(g₀ t*θA t j)) 0)
    (calA : Nat→Fin h→Fin a→R)
    (calLA : ∀ i j,RealConverges
      (fun t=>coordinates (fun k=>orthogonalResidual (W (τA t)) (fr.2.2.2.2.2.2.2.1 (τA t))
        (Z (τA t) (A k))) (calA t i) j) (E i j))
    (cRoomA : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (calA t i j/(g₀ t*θA t j))≤C)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B) (ab : ∀ i j,A i≠B j)
    (v : CentroidBlock m→Fin (n+6)→R)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id) (bz : pb.weight=0)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (σ : Nat→Nat) (ss : StrictSteps σ) (κ : Nat→R) (κp : ∀ t,0<κ t)
    (P : Nat→Fin (n+6)→R) (κL : RealConverges κ 0)
    (x : Fin (n+6)→R) (c : R) (cp : 0<c)
    (anti : x=(fun j=> -(c*pb.val j)))
    (nz : ∃ j,x j≠0)
    (EI : CoordinateIndependent (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ))))) :
    let τ := fun t=>τA (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (θA (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (pb.α (τ t))
    let Rf := fun t=>orthogonalResidual (fun i=>W (τ t) (pb.p i)) (pb.h (τ t)) (V t)
    (∀ j,RealConverges (fun t=>κ t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (x j)) →
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Rf t)) K →
    ∃ χ : Nat→Nat,StrictSteps χ ∧ ∃ θ : Nat→Fin (a+(b+1))→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (τ (χ t))*s (τ (χ t))*zeroSelfDeficit
         (fun l=>Z (τ (χ t)) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ))) i)
        (orthogonalResidual (W (τ (χ t))) (fr.2.2.2.2.2.2.2.1 (τ (χ t)))
          (coordinates (fun l=>Z (τ (χ t)) (Fin.addCases A B l)) (θ t)))=0) := by
  intro τ U V Rf xL xG rel
  have ts : StrictSteps τ := strict_steps_compose_sequences τA σ ssA ss
  let Lτ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l τ ts
  let Lσ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l σ ss
  let sτ := fun t=>s (τ t)
  let u := fun t=>RB.w (τ t)
  let β := fun t=>pb.α (τ t)
  let I := fun t j=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B j)) 0
  have uz : RealConverges u 0 := bz ▸ Lτ _ _ RB.wl
  obtain ⟨δ,ds,gB,gBp,gapB,_,sReady,roomBeta⟩ := diagonal_two_historical_rooms u sτ (fun _=>RB.wp _) uz
    (fun t=>le_of_lt (sp _)) β I (fun t j=>pb.ap _ _) (fun t=>pb.am _)
    (fun _ _=>le_of_lt (compact_weight_positive _ _)) (fun j=>Lτ _ _ (RB.scaleRoom j)) (fun j=>Lτ _ _ (RB.fine j)) 0
  let Lδ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l δ ds
  let ρ := fun t=>τ (δ t)
  have rs := strict_steps_compose_sequences τ δ ts ds
  let Wρ := fun t=>W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let uρ := fun t=>u (δ t)
  let βρ := fun t=>β (δ t)
  let gA := fun t=>g₀ (σ (δ t))
  let α := fun t=>θA (σ (δ t))
  let κρ := fun t=>κ (δ t)
  let hw := fr.2.2.2.2.2.2.2.1
  let F := fun j : Fin b=>v (B j.succ)
  let BB := fun t i=>orthogonalResidual (Wρ t) (hw (ρ t)) (Zρ t (B i))
  obtain ⟨CalB,LCalB,rCalB⟩ := regular_simplex_probe_rows_from_compact_densities BB F (fun j : Fin b=>j.succ)
    (fun t=>I (δ t)) βρ gB gBp (fun t i=>pb.ap _ _)
    (fun i j=>Lδ _ _ (Lτ _ _ (RB.rawScaledL i.succ j))) (fun i=>roomBeta i.succ)
  obtain ⟨j,xj⟩ := nz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>orthogonalResidual (Wρ t) (hw (ρ t)) (U (δ t)) j)
    gA κρ (x j) xj (fun t=>κp (δ t)) (Lδ _ _ (Lσ _ _ (smallA j))) (Lδ _ _ (xG j))
  have roomA i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (calA (σ (δ t)) i j/(gA t*α t j))≤C := by
    obtain ⟨C,C0,N,Q⟩ := cRoomA i j
    exact ⟨C,C0,N,fun t ht=>Q _ (Nat.le_trans ht
      (AwgnBisection.strict_steps_ge_id _ (strict_steps_compose_sequences σ δ ss ds) t))⟩
  have xB j : RealConverges (fun t=>uρ t*coordinates (BB t) (βρ t) j) (pb.val j) :=
    Lδ _ _ (Lτ _ _ (RB.macroL j))
  have ol j : RealConverges (fun t=>u t*Rf t j) (pb.val j) := Lτ _ _ (RB.ownMacroL j)
  have neg := nested_fine_macro_deficit_limit U V P Rf κ u K x pb.val (fun t=>le_of_lt (κp t))
    (fun _=>le_of_lt (RB.wp _)) κL uz xL ol rel
  have oldB i j : NestedPairCoarseGauges s (fun t=>pb.α t i) (fun t=>pb.α t j)
      (fun t=>centroidRawProfile (Z t (B i))) (fun t=>centroidRawProfile (Z t (B j))) := by
    apply nested_pair_coarse_gauges_replay _ (fun _=>1) pb.major pb.α
    · intro t;grind only
    · exact pb.ap
    · exact pb.major0
    · exact fun t i=>AwgnFieldToolkit.le_trans (by grind only : (0:R)≤1) (site_profile_ge_one (fun _ : Fin 1=>Z t (B i)) 0)
    · intro t i;have H:=pb.ap t i;grind only
    · intro t i;have H:=pb.ap t i;grind only
    · exact pb.majorN
    · exact pb.majorL
  have BRate := weighted_rates_from_either_nested_gauge (fun t i=>Z t (B i)) pb.α s (fun _=>1) K K0 sp pb.ap
    (fun _=>by grind only) (fun t i j ne=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (bg i) (bg j) (fun z=>ne (bi z)))
    (fun i j _=>Or.inl (oldB i j))
  have eB i j : RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun l=>Z (ρ t) (B l)) K i j*βρ t j/βρ t i) 0 := by
    have S := limit_along_strict_steps _ _ (BRate i j) ρ rs
    have d1 (x : R) : x/(1:R)=x := by
      have H := AwgnFieldToolkit.div_mul_cancel (a:=x) (show (1:R)≠0 by grind only)
      grind only
    simpa only [βρ,β,ρ,d1] using S
  have sg i : good (Fin.addCases A B i) := Fin.addCases (motive:=fun i=>good (Fin.addCases A B i))
    (fun i=>by simpa only [Fin.addCases_left] using ag i) (fun i=>by simpa only [Fin.addCases_right] using bg i) i
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  obtain ⟨J,θ,θp,θm,θrate,probe⟩ := multistage_double_history_retune_from_actual_rates Wρ E F pb.val EI
    Zρ o good A B ix sg (fin_join_injective_disjoint A B ai bi ab)
    (fun t=>s (ρ t)) κρ gA uρ gB K H Q S G frρ (fun t=>g₀p _) (fun t=>κp _)
    (fun _=>RB.wp _) gBp gap gapB α (fun t=>calA (σ (δ t))) βρ CalB
    (fun t j=>θAp _ _) (fun t=>θAm _) (fun t j=>pb.ap _ _) (fun t=>pb.am _)
    roomA rCalB c (-(dot x pb.val)) cp
    (fun i j=>Lδ _ _ (Lσ _ _ (calLA i j))) xB LCalB
    (fun j=>by rw [←congrFun anti j];exact Lδ _ _ (xG j)) (Lδ _ _ neg)
    (fun j=>Lδ _ _ (Lσ _ _ (srA j))) sReady (fun i j=>Lδ _ _ (Lσ _ _ (rateA i j))) eB
  let χ := fun t=>δ (t+J)
  have χs : StrictSteps χ := strict_steps_compose_sequences δ (fun t=>t+J) ds (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  exact ⟨χ,χs,θ,θp,θm,θrate,probe⟩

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
