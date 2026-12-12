import AWGNTenthTwoPairsThreeRegularPreparedHistory
import AWGNMultistageRegularFixedProbesHistory
import AWGNTenthTwoPairsThreeRegularFullSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem TwoPairsThreeRegularDivergentPacket.absorb_history_support {m n f a h b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (take : Fin b→Fin 3) (ti : Function.Injective take) (dis : ∀ i j,L.D (take i)≠A j)
    (E : Fin h→Fin (n+5)→R) (EI : CoordinateIndependent E)
    (EW : ∀ i j,dot (P.W0 i) (E j)=0) (EV : ∀ i j,dot (E i) (v (L.D (take j)))=0)
    (α : Nat→Fin a→R) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (g : Nat→R) (gp : ∀ t,0<g t) (Cal : Nat→Fin h→Fin a→R)
    (Q : Nat→Fin (n+5)→R)
    (c : Fin b→R) (cp : ∀ i,0<c i) :
    let B := fun i=>L.D (take i)
    let V := fun i=>v (B i)
    let x := fun j=> -(coordinates V c j)
    let A' : Fin (a+b)→CentroidBlock m := Fin.addCases A B
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let Y := fun t=>coordinates (fun i=>Z (σ t) (A i)) (α t)
    let proj := fun t (q : Fin (n+5)→R)=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) q
    RealConverges (fun t=>g t/κ t) 0 →
    (∀ i,RealConverges (fun t=>s (σ t)/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (σ t)) (fun t=>α t i) (fun t=>α t j)
      (fun t=>centroidRawProfile (Z (σ t) (A i))) (fun t=>centroidRawProfile (Z (σ t) (A j)))) ∨
      (NestedDirectedSharpGauges (fun t=>s (σ t)) (fun t=>α t i) (fun t=>α t j)
        (fun t=>K-dot (Z (σ t) (A i)) (Z (σ t) (A j))))) →
    (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C) →
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>proj t (Z (σ t) (A l))) (Cal t i) j) (E i j)) →
    RealConverges κ 0 →
    (∀ j,RealConverges (fun t=>κ t*Q t j) (x j)) →
    (∀ j,RealConverges (fun t=>κ t*proj t (Y t) j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (Y t) (Z (σ t) (B i))) (fun t=>dot (Q t) (Z (σ t) (B i))) K) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (σ (t+J))*s (σ (t+J))*
        zeroSelfDeficit (fun l=>Z (σ (t+J)) (A' l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (joinVectors E V i) (proj (t+J)
        (coordinates (fun j=>Z (σ (t+J)) (A' j)) (θ t)))=0) ∧
      ∃ gh : Nat→R,(∀ t,0<gh t) ∧
        (∀ j,RealConverges (fun t=>gh t*proj (t+J)
          (coordinates (fun i=>Z (σ (t+J)) (A' i)) (θ t)) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (σ (t+J))/(gh t*θ t i)) 0) ∧
        (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (σ (t+J))) (fun t=>θ t i) (fun t=>θ t j)
          (fun t=>centroidRawProfile (Z (σ (t+J)) (A' i))) (fun t=>centroidRawProfile (Z (σ (t+J)) (A' j)))) ∨
          (NestedDirectedSharpGauges (fun t=>s (σ (t+J))) (fun t=>θ t i) (fun t=>θ t j)
            (fun t=>K-dot (Z (σ (t+J)) (A' i)) (Z (σ (t+J)) (A' j))))) ∧
        ∃ Cal' : Nat→Fin (h+b)→Fin (a+b)→R,
          (∀ i j,RealConverges (fun t=>coordinates
            (fun k=>proj (t+J) (Z (σ (t+J)) (A' k))) (Cal' t i) j)
            (joinVectors E V i j)) ∧
          (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal' t i j/(gh t*θ t j))≤C) := by
  intro B V x A' κ Y proj gap sr hist room cL κ0 xL xG rel
  let Wσ := fun t=>P.W (σ t)
  let Zσ := fun t=>Z (σ t)
  let sσ := fun t=>s (σ t)
  let good := fun D=>D∈base
  let fσ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga σ ss P.frame
  let Lσ := fun (u : Nat→R) (c : R) (H : RealConverges u c)=>limit_along_strict_steps u c H σ ss
  let inv := fun t i=>compactSiteWeight (fun _ : Fin 1=>Zσ t (B i)) 0
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have vi : CoordinateIndependent V := independent_injective_owner_subframe _ L.dd take (fun _ _ h=>ti h)
  have ind : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join _ _ EI vi EV
  have vn i j : dot (P.W0 i) (V j)=0 :=
    geom.2.1 _ (L.dm (take j)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (L.dm (take j))) i
  have ew i j : dot (P.W0 i) (joinVectors E V j)=0 :=
    Fin.addCases (motive:=fun j=>dot (P.W0 i) (joinVectors E V j)=0)
      (fun j=>by simpa only [joinVectors,Fin.addCases_left] using EW i j)
      (fun j=>by simpa only [joinVectors,Fin.addCases_right] using vn i j) j
  have Ai : Function.Injective A' := fin_join_injective_disjoint A B ai (fun _ _ h=>ti (L.di h))
    (fun j i=>Ne.symm (dis i j))
  have Ag i : good (A' i) := Fin.addCases (motive:=fun i=>good (A' i))
    (fun j=>by simpa only [A',Fin.addCases_left] using ag j)
    (fun j=>by simpa only [A',B,Fin.addCases_right] using L.dm (take j)) i
  have wL j : RealConverges (fun t=>inv t j) 0 := by
    simpa only [inv,Zσ,B,L.dz] using Lσ _ _ (P.iw _ (L.dm (take j)))
  have ivL i j : RealConverges (fun t=>inv t i*Zσ t (B i) j) (V i j) := Lσ _ _ (P.iv _ (L.dm (take i)) j)
  have defL j := nested_fine_macro_deficit_limit Y (fun t=>Zσ t (B j)) Q (fun t=>Zσ t (B j)) κ (fun t=>inv t j)
    K x (V j) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    κ0 (wL j) xL (ivL j) (rel j)
  exact multistage_regular_fixed_probes_history Wσ P.W0 geom.1 (fun i j=>Lσ _ _ (P.WL i j))
    E V ind ew Zσ P.o good A B Ag Ai sσ κ g K P.H P.Q P.Sa P.Ga fσ K0 (fun _=>sp _) gp
    (fun _=>compact_weight_positive _ _) gap α Cal ap am room x c (fun j=> -(dot x (V j))) cp rfl
    cL ivL wL xG defL sr hist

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
