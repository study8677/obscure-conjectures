import AWGNTenthTwoPairsThreeRegularProperFirstHistorical
import AWGNPhysicalCenteredSimplexPacketFive
import AWGNMultistageRegularFixedProbesHistory
import AWGNTriangleRegularHistoricalPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure ActivatedSimplexGuards {m n d a h : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (E : Fin h→Fin d→R) where
  σ : Nat→Nat
  ss : StrictSteps σ
  θ : Nat→Fin a→R
  tp : ∀ t i,0<θ t i
  tm : ∀ t,finSum (θ t)=1
  rate : ∀ i j,RealConverges (fun t=>s (σ t)*s (σ t)*
    zeroSelfDeficit (fun l=>Z (σ t) (A l)) K i j*θ t j/θ t i) 0
  probe : ∀ t i,dot (E i) (orthogonalResidual (W (σ t)) (fr.2.2.2.2.2.2.2.1 (σ t))
    (coordinates (fun j=>Z (σ t) (A j)) (θ t)))=0
  g : Nat→R
  gp : ∀ t,0<g t
  small : ∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (σ t)) (fr.2.2.2.2.2.2.2.1 (σ t))
    (coordinates (fun i=>Z (σ t) (A i)) (θ t)) j) 0
  sr : ∀ i,RealConverges (fun t=>s (σ t)/(g t*θ t i)) 0
  hist : ∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (σ t)) (fun t=>θ t i) (fun t=>θ t j)
    (fun t=>centroidRawProfile (Z (σ t) (A i))) (fun t=>centroidRawProfile (Z (σ t) (A j)))) ∨
    (NestedDirectedSharpGauges (fun t=>s (σ t)) (fun t=>θ t i) (fun t=>θ t j)
      (fun t=>K-dot (Z (σ t) (A i)) (Z (σ t) (A j))))
  Cal : Nat→Fin h→Fin a→R
  cL : ∀ i j,RealConverges (fun t=>coordinates
    (fun k=>orthogonalResidual (W (σ t)) (fr.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (A k))) (Cal t i) j) (E i j)
  cRoom : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*θ t j))≤C

set_option maxHeartbeats 14500000 in
theorem physical_simplex_first_regular_activation {m n a h b d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (v : CentroidBlock m→Fin d→R) (pk : SimplexCompactCovering W W0 Z o good A s K S v id)
    (wz : pk.weight=0)
    (P : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pk)
    (ix : Fin a) (pick : Fin h→Fin a) (c : Fin b→R) (cp : ∀ i,0<c i)
    (anti : pk.val=(fun j=> -(coordinates (fun i=>v (B i)) c j))) :
    let C : Fin (a+b)→CentroidBlock m := Fin.addCases A B
    let E := fun i=>v (A (pick i))
    let V := fun i=>v (B i)
    let inv := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    CoordinateIndependent (joinVectors E V) →
    (∀ i j,dot (W0 i) (joinVectors E V j)=0) →
    (∀ i j,RealConverges (fun t=>inv t i*Z t (B i) j) (V i j)) →
    (∀ i,RealConverges (fun t=>inv t i) 0) →
    (∀ i j,B i≠A j) →
    Nonempty (ActivatedSimplexGuards W Z o good s K H Q S G fr C (joinVectors E V)) := by
  intro C E V inv EI EW vL zL dis
  let X := fun t i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))
  let I := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
  have wpL : RealConverges P.w 0 := by simpa only [wz] using P.wl
  obtain ⟨σ,ss,g,gp,gap,_,sR,zR⟩ := diagonal_two_historical_rooms P.w s P.wp wpL fr.2.1 pk.α I
    pk.ap pk.am (fun _ _=>le_of_lt (compact_weight_positive _ _)) P.scaleRoom P.fine ix
  let Lσ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h σ ss
  obtain ⟨D,DL,room⟩ := regular_simplex_probe_rows_from_compact_densities (fun t=>X (σ t))
    E pick (fun t=>I (σ t)) (fun t=>pk.α (σ t)) g gp (fun t=>pk.ap (σ t))
    (fun i j=>Lσ _ _ (P.rawScaledL (pick i) j)) (fun i=>zR (pick i))
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pk.α t)
  let owned := fun t=>orthogonalResidual (fun j=>W t (pk.p j)) (pk.h t) (U t)
  have defL i : RealConverges (fun t=>P.w t*inv t i*(K-dot (U t) (Z t (B i)))) (-(dot pk.val (V i))) := by
    apply nested_fine_macro_deficit_limit U (fun t=>Z t (B i)) owned (fun t=>Z t (B i)) P.w
      (fun t=>inv t i) K pk.val (V i) (fun t=>le_of_lt (P.wp t)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wpL (zL i) P.ownMacroL (vL i)
    exact covering_simplex_external_relative pk _ (bg i) (dis i)
  have old i j : NestedPairCoarseGauges s (fun t=>pk.α t i) (fun t=>pk.α t j)
      (fun t=>centroidRawProfile (Z t (A i))) (fun t=>centroidRawProfile (Z t (A j))) := by
    apply nested_pair_coarse_gauges_replay _ (fun _=>1) pk.major pk.α
    · intro t;grind only
    · exact pk.ap
    · exact pk.major0
    · exact fun t i=>AwgnFieldToolkit.le_trans (by grind only : (0:R)≤1) (site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0)
    · intro t i;have H:=pk.ap t i;grind only
    · intro t i;have H:=pk.ap t i;grind only
    · exact pk.majorN
    · exact pk.majorL
  let frσ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr
  have sg i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun i=>by simpa only [C,Fin.addCases_left] using ag i) (fun i=>by simpa only [C,Fin.addCases_right] using bg i) i
  have full j : RealConverges (fun t=>P.w (σ t)*orthogonalResidual (W (σ t)) (fr.2.2.2.2.2.2.2.1 (σ t)) (U (σ t)) j) (pk.val j) := by
    have eq t : orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (U t)=coordinates (X t) (pk.α t) := by
      unfold U X;rw [weighted_projection_residual_commute]
    simpa only [eq] using Lσ _ _ (P.macroL j)
  obtain ⟨J,θ,tp,tm,rate,probe,g',gp',small,sr,hist,Cal,calL,cRoom⟩ :=
    multistage_regular_fixed_probes_history (fun t=>W (σ t)) W0 WI (fun i j=>Lσ _ _ (WL i j))
      E V EI EW (fun t=>Z (σ t)) o good A B sg dist (fun t=>s (σ t)) (fun t=>P.w (σ t)) g
      K H Q S G frσ K0 (fun t=>sp (σ t)) gp (fun t=>P.wp (σ t)) gap (fun t=>pk.α (σ t)) D
      (fun t=>pk.ap (σ t)) (fun t=>pk.am (σ t)) room pk.val c (fun i=> -(dot pk.val (V i))) cp anti DL
      (fun i j=>Lσ _ _ (vL i j)) (fun i=>Lσ _ _ (zL i)) full (fun i=>Lσ _ _ (defL i)) sR
      (fun i j _=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss (old i j)))
  exact ⟨⟨(fun t=>σ (t+J)), (fun t=>by
    have T:=ss (t+J); change σ (t+J)<σ (t+1+J)
    rwa [show t+1+J=t+J+1 by omega]),θ,tp,tm,rate,probe,g',gp',small,sr,hist,Cal,calL,cRoom⟩⟩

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
