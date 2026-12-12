import AWGNPhysicalPairSingletonOwnerUnion
import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNFourteenthRankThreeOpposedTwoGuardPacket
import AWGNStableGroupWitnessFromHead
import AWGNSecondRetuneFromActualRates
import AWGNMultistageRegularFixedProbesHistory
import AWGNFourteenthOpposedGaugeHistory
import AWGNTenthTwoPairsThreeRegularProperFirstHistorical
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.head_absorbs_supported_guards_stage {m n f h b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (I : Fin b→Fin B.b) (Ii : Function.Injective I) (bp : 0<b)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D (I d)))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (wz : R0.Ω=0) (c : Fin b→R) (cp : ∀ a,0<c a)
    (opp : R0.x=(fun a=> -(coordinates (fun d=>v (B.D (I d))) c a))) :
    let ρ := fun t=>R0.σ t+H.J
    let rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
    let good := fun D=>D∈base
    let Wρ := fun t=>P.W (ρ t)
    let Zρ := fun t=>Z (ρ t)
    let sρ := fun t=>s (ρ t)
    let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
    Nonempty (ActivatedSimplexGuards Wρ Zρ P.o good sρ K P.H P.Q P.S P.G fr
      (Fin.addCases (B.opposedSites i j) (fun d=>B.D (I d)))
      (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun d=>v (B.D (I d))))) := by
  intro ρ rs good Wρ Zρ sρ fr
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let D := fun d=>v (B.D (I d))
  let E := B.opposedProbes i j (P.cov j).pk.val
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Ew a b : dot (P.W0 a) (E b)=0 := H.pW a b
  have DW a d : dot (P.W0 a) (D d)=0 := geom.2.1 _ (B.dm (I d)) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (I d))) a
  have ED a d : dot (E a) (D d)=0 := Fin.cases (motive:=fun a=>dot (E a) (D d)=0) (qd d)
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (D d)=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ (I d))
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ (I d)) a) a
  let E' := joinVectors E D
  have EI : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd I (fun _ _ e=>Ii e)) ED
  have E'W a b : dot (P.W0 a) (E' b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (E' b)=0)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_left] using Ew a b)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_right] using DW a b) b
  let D0 := fun d=>B.D (I d)
  let M : Fin (((B.k i+1)+(B.k j+1))+b)→CentroidBlock m := Fin.addCases A D0
  have ds d a : B.D (I d)≠A a := by
    refine Fin.addCases (motive:=fun a=>B.D (I d)≠A a) ?_ ?_ a
    · intro a;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da (I d) i a
    · intro a;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da (I d) j a
  have MI : Function.Injective M :=
    fin_join_injective_disjoint A D0 H.inj (fun _ _ e=>Ii (B.di e)) (fun a b=>Ne.symm (ds b a))
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun d=>by simpa only [M,Fin.addCases_right] using B.dm (I d)) a
  let U := fun t=>coordinates (fun a=>Z (ρ t) (A a)) (H.α (R0.σ t))
  let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let g := fun t=>H.g (R0.σ t)
  let α := fun t=>H.α (R0.σ t)
  let cal := fun t=>H.Cal (R0.σ t)
  let inv := fun t d=>compactSiteWeight (fun _ : Fin 1=>Zρ t (B.D (I d))) 0
  have qL : RealConverges q 0 := wz ▸ R0.wL
  have dL d : RealConverges (fun t=>inv t d) 0 := B.dz (I d) ▸ Lρ _ _ (P.iw _ (B.dm (I d)))
  have t0 : ∃ a,R0.x a≠0 := by
    apply Classical.byContradiction
    intro no
    have Z0 : ∀ a,coordinates D c a=0 := by
      intro a
      have J := congrFun opp a
      have zx : R0.x a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
      rw [zx] at J
      change 0= -(coordinates D c a) at J
      grind only
    let d : Fin b := ⟨0,bp⟩
    have pI := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd I (fun _ _ e=>Ii e)
    have e := pI c Z0 d
    have p := cp d
    grind only
  obtain ⟨u,xu⟩ := t0
  let Lσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H R0.σ R0.ss
  have gap := vanishing_to_nonzero_scale_ratio
    (fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t) u)
    g q (R0.x u) xu (fun _=>compact_weight_positive _ _) (Lσ _ _ (H.van u)) (R0.xG u)
  have room a b : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cal t a b/(g t*α t b))≤C := by
    obtain ⟨C,C0,N,Q⟩ := H.cRoom a b
    exact ⟨C,C0,N,fun t ht=>Q _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id _ R0.ss t))⟩
  have deficit d := nested_fine_macro_deficit_limit U (fun t=>Zρ t (B.D (I d))) Q (fun t=>Zρ t (B.D (I d)))
    q (fun t=>inv t d) K R0.x (D d) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    qL (dL d) R0.xL (fun a=>Lρ _ _ (P.iv _ (B.dm (I d)) a)) (R0.head.external_relative (B.D (I d)) (B.dm (I d)) (ds d))
  have hist u w (ne : u≠w) :
      (NestedPairCoarseGauges sρ (fun t=>α t u) (fun t=>α t w)
        (fun t=>centroidRawProfile (Zρ t (A u))) (fun t=>centroidRawProfile (Zρ t (A w)))) ∨
      (NestedDirectedSharpGauges sρ (fun t=>α t u) (fun t=>α t w)
        (fun t=>K-dot (Zρ t (A u)) (Zρ t (A w)))) := by
    rcases oldG u w ne with coarse|sharp
    · exact Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ R0.σ R0.ss coarse)
    · exact Or.inr (nested_directed_sharp_along_steps _ _ _ _ R0.σ R0.ss sharp)
  obtain ⟨J,θ,θp,θm,θrate,probe,gh,ghp,small,hroom,history,Cal,CalL,CalRoom⟩ := multistage_regular_fixed_probes_history Wρ P.W0 geom.1
    (fun a b=>Lρ _ _ (P.WL a b)) E D EI E'W Zρ P.o good A D0 mg MI sρ q g K P.H P.Q P.S P.G
    fr K0 (fun t=>sp (ρ t)) (fun t=>H.gp (R0.σ t)) (fun _=>compact_weight_positive _ _) gap α cal
    (fun t=>H.pos (R0.σ t)) (fun t=>H.mass (R0.σ t)) room R0.x c (fun d=> -(dot R0.x (D d)))
    cp opp (fun a b=>Lσ _ _ (H.cL a b)) (fun d a=>Lρ _ _ (P.iv _ (B.dm (I d)) a)) dL
    R0.xG deficit (fun a=>Lσ _ _ (H.room a)) hist
  exact ⟨⟨(fun t=>t+J),(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),θ,θp,θm,
    θrate,probe,gh,ghp,small,hroom,history,Cal,CalL,CalRoom⟩⟩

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
