import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNTenthActualTwoPairsThreeRegularBegin
import AWGNPairRegularFirstActivationHistoricalProbes
import AWGNTenthFullSupportClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 17000000 in
theorem TwoPairsThreeRegularDivergentPacket.activate_regular_subset_history {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (r : Fin 2) (wz : (P.pk r).weight=0)
    (pick : Fin b→Fin 3) (pi : Function.Injective pick)
    (coef : Fin b→R) (act : ∀ a,0<coef a)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D (pick a))) coef j))) :
    let A := pairRegularSites (L.A r) (fun a=>L.D (pick a))
    let a := v (L.A r 0)
    let Ref : Fin (b+1)→Fin (n+5)→R := Fin.cases (fun j=>a j/dot a a) (fun i=>v (L.D (pick i)))
    ∃ J : Nat,∃ θ : Nat→Fin (2+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (A l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (Ref i)
        (orthogonalResidual (P.W (t+J)) (P.frame.2.2.2.2.2.2.2.1 (t+J)) (coordinates (fun j=>Z (t+J) (A j)) (θ t)))=0) ∧
      ∃ g : Nat→R,(∀ t,0<g t) ∧
        (∀ j,RealConverges (fun t=>g t*orthogonalResidual (P.W (t+J)) (P.frame.2.2.2.2.2.2.2.1 (t+J))
          (coordinates (fun i=>Z (t+J) (A i)) (θ t)) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(g t*θ t i)) 0) ∧
        (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
          (fun t=>centroidRawProfile (Z (t+J) (A i))) (fun t=>centroidRawProfile (Z (t+J) (A j)))) ∨
          (NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
            (fun t=>K-dot (Z (t+J) (A i)) (Z (t+J) (A j))))) ∧
        ∃ Cal : Nat→Fin (b+1)→Fin (2+b)→R,
          (∀ i j,RealConverges (fun t=>coordinates
            (fun k=>orthogonalResidual (P.W (t+J)) (P.frame.2.2.2.2.2.2.2.1 (t+J)) (Z (t+J) (A k))) (Cal t i) j)
            (Ref i j)) ∧
          (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*θ t j))≤C) := by
  classical
  intro A a Ref
  let VA := L.A r
  let D := fun i=>L.D (pick i)
  let α := (P.pk r).α
  let U := fun t=>coordinates (fun i=>Z t (VA i)) (α t)
  let U' := fun t=>orthogonalResidual (fun i=>P.W t ((P.pk r).p i)) ((P.pk r).h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>U' t) 0
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  let hw := P.frame.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have av : ∃ j,(P.pk r).val j≠0 := by
    by_cases H : ∃ j,(P.pk r).val j≠0
    · exact H
    · have V : (P.pk r).val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := (P.pk r).mass
      rw [wz,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  have aP : 0<dot (v (VA 0)) (v (VA 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (L.am r 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at H
  let C0 := fun j=>v (VA 0) j/dot (v (VA 0)) (v (VA 0))
  let C : Fin (b+1)→Fin (n+5)→R := Fin.cases C0 (fun i=>v (D i))
  have eC : C0=(fun j=>(1/dot (v (VA 0)) (v (VA 0)))*v (VA 0) j) := by funext j;dsimp [C0];grind only
  have cP : 0<dot C0 C0 := by
    have J := inverse_positive_of_positive _ aP
    rw [eC,dot_scale_right_real,dot_scale_left_real]
    exact mul_pos J (mul_pos J aP)
  have cD i : dot C0 (v (D i))=0 := by rw [eC,dot_scale_left_real,L.eo r (pick i),AwgnFieldToolkit.mul_zero]
  have di : Function.Injective D := fun i j h=>pi (L.di h)
  have VI : CoordinateIndependent (fun i=>v (D i)) := independent_injective_owner_subframe _ L.dd pick (fun _ _ h=>pi h)
  have cI : CoordinateIndependent C := append_singleton_orthogonal_basis_general (fun i=>v (D i)) C0 VI cP cD
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 D dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
      (fun t=>compact_weight_profile_mass _ _) (P.iv D dg) i
  have basePacket : normalizedPhysicalPairPacket P.W hw (fun i j=>Z i (VA j)) s α w (v (VA 0)) (P.pk r).val :=
    ⟨(P.pk r).ap,physical_opposite_pair_full_normalizer P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      s K P.H P.Q P.Sa P.Ga P.frame VA (L.am r) (P.pk r).p (P.pk r).h α (P.pk r).ap (P.pk r).am w wp
      (fun i=>v (VA i)) (P.pk r).val av (P.pk r).Wval (P.c r) (P.cp r) (P.op r) aP (P.pk r).side (P.pk r).sideL
      (fun i=>P.iv _ (L.am r i)) (P.pk r).valL (P.pk r).sideOrth⟩
  have zR i : RealConverges (fun t=>s t/inv t (D i)) 0 := by
    have E t : s t/inv t (D i)=s t*centroidRawProfile (Z t (D i)) := by
      have M : inv t (D i)*centroidRawProfile (Z t (D i))=1 := compact_weight_profile_mass _ _
      have nz : inv t (D i)≠0 := by have H:=compact_weight_positive (fun _ : Fin 1=>Z t (D i)) 0;change 0<inv t (D i) at H;grind only
      have P := div_mul_cancel (a:=s t) nz
      have Q := div_mul_cancel (a:=1) nz
      grind only
    simpa only [E] using P.frame.1 _ (L.dm (pick i))
  have proj i := raw_normal_compact_limit_preserved P.W P.W0 hw geom.1 P.WL (fun t=>Z t (D i))
    (fun t=>inv t (D i)) (v (D i)) (norm _ (L.dm (pick i))) (P.iv _ (L.dm (pick i)))
  have ag i : A i∈base := Fin.addCases (m:=2) (n:=b)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm (pick i)) i
  have ai : Function.Injective A := fin_join_injective_disjoint VA D (L.ai r) di
    (fun i j=>Ne.symm (L.ad (pick j) r i))
  obtain ⟨J,γ,γp,γm,rate,probe,g,gp,gL,sRoom,history,Dcal,DL,Droom⟩ := physical_pair_regular_first_activation_historical_probes P.W P.W0 Z P.o
    (fun D=>D∈base) VA D (L.am r) (fun i=>L.dm (pick i)) ai s w (P.pk r).major α (fun t i=>inv t (D i))
    K P.H P.Q P.Sa P.Ga K0 P.frame sp wp
    (fun _ _=>compact_weight_positive _ _) (P.pk r).am (v (VA 0)) (P.pk r).val
    (fun i=>v (D i)) coef act aRep cI
    (P.pk r).major0 (P.pk r).majorN (P.pk r).majorL sL (by simpa only [id,wz] using (P.pk r).weightL)
    (fun i=>by rw [←L.dz (pick i)];exact P.iw _ (L.dm (pick i))) zR (fun i=>P.iv _ (L.dm (pick i)))
    (fun t i=>compact_weight_profile_mass _ _) basePacket U' (P.pk r).valL
    (fun i=>covering_pair_external_relative_five (P.pk r) (D i) (L.dm (pick i)) (L.ad (pick i) r)) proj
  exact ⟨J,γ,γp,γm,rate,probe,g,gp,gL,sRoom,history,Dcal,DL,Droom⟩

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
