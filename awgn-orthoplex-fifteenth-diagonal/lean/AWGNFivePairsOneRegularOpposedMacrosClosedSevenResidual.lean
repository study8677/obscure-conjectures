import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFivePairsOneRegularOpposedMacrosRecycledFirstSevenResidual
import AWGNSecondRetuneFromActualRates
import AWGNFivePairsOneRegularOpposedHalfplaneSevenResidual
import AWGNDualCenteredPhysicalSimplexOpposedRecycledSevenResidual
import AWGNOpposedProbedMergeUnderSingletonGuardSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.two_opposed_macs_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin 5→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fi : Function.Injective F) (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (r t : Fin 5) (rt : r≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kp : ∀ k,k≠r→k≠t→0<(P.pk k).weight)
    (ab : OpposedNormalRays (P.pk t).val (P.pk r).val) :
    let M : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t)
    let ix := spare_three_of_fiveSevenResidual r t
    let B : Fin 3→Fin 2→CentroidBlock m := fun j=>A (ix j)
    let q := (P.pk t).val
    let _E : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _ : Fin 3=>Fin (n+7)→R) q
      (Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun i : Fin 1=>v (A r i.succ)) (fun i : Fin 1=>v (A t i.succ)))
    let A₅ := appendReservedOwner M D
    ∃ σ,StrictSteps σ ∧ ∃ α : Nat→Fin 5→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
      HasTargetDotEdges (4+f) (fun t=>Fin.cases (coordinates (fun i=>Z (σ t) (A₅ i)) (α t))
        (Fin.addCases (m:=3) (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (ix i)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro M ix B q E A₅
  have kr k : ix k≠r := (spare_three_of_five_validSevenResidual r t k rt).1
  have kt k : ix k≠t := (spare_three_of_five_validSevenResidual r t k rt).2
  have ixI : Function.Injective ix := fun i j h=>spare_three_of_five_injectiveSevenResidual r t i j rt h
  obtain ⟨EInd,ED,ψ,ps,γ,γp,γm,rates,_probe,phase⟩ := P.two_opposed_macs_recycled_first_merge
    K0 sp ag ai dis fi fg fd az ep l lp lz D dg dz dp da df EI DE pairOr r t rt rz tz kp ab
  rcases phase with H | ⟨Q,c,g,Cal,cp,gp,gap,sRoom,cRoom,cL,q0,qL,glob,rel,Bz,Fz⟩
  · let θ := fun t=>appendReservedOwner (γ t) (0:R)
    have θm t : finSum (θ t)=1 := by
      rw [show θ t=appendReservedOwner (γ t) 0 from rfl,appended_reserved_owner_mass,γm,AwgnFieldToolkit.add_zero]
    have θ0 t j : 0≤θ t j := Fin.addCases (m:=4) (n:=1) (motive:=fun j=>0≤θ t j)
      (fun j=>by simpa only [θ,append_reserved_owner_left] using le_of_lt (γp t j))
      (fun j=>by simp only [θ,append_reserved_owner_right];exact AwgnFieldToolkit.le_refl) j
    have Eq t : coordinates (fun j=>Z (ψ t) (A₅ j)) (θ t)=coordinates (fun j=>Z (ψ t) (M j)) (γ t) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=4) (k:=1)]
      simp only [A₅,θ,append_reserved_owner_left,append_reserved_owner_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨ψ,ps,θ,θ0,θm,by simpa only [Eq] using H⟩
  · let Zψ := fun t=>Z (ψ t)
    let Wψ := fun t=>P.W (ψ t)
    let sψ := fun t=>s (ψ t)
    let gGood := fun D=>D∈base
    let fψ := physical_mixed_frame_along_strict_steps Z P.W P.o gGood s K P.H P.Q P.Sa P.Ga ψ ps P.frame
    let gQ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Zψ t D) 0
    let G := fun t=>coordinates (fun j=>Zψ t (M j)) (γ t)
    let V₁ : Fin 1→Fin (n+7)→R := fun _=>v D
    let D₁ : Fin 1→CentroidBlock m := fun _=>D
    let E₄ := AwgnFieldProjection.joinVectors E V₁
    let vlim := fun j=> -(c*v D j)
    let Lψ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ψ ps
    have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o gGood s K P.H P.Q P.Sa P.Ga P.frame
    have norms D (dg : D∈base) i : dot (P.W0 i) (v D)=0 := geo.2.1 _ dg _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
    have jE : E=Fin.cases q (Fin.cases (v (A r 1)) (fun _ : Fin 1=>v (A t 1))) := by
      funext i
      have H : ∀ i : Fin 3,i=0∨i=1∨i=2 := by decide
      rcases H i with h|h|h <;> subst i <;> rfl
    have nE i j : dot (P.W0 i) (E j)=0 := by
      rw [jE]
      refine Fin.cases (motive:=fun j=>dot (P.W0 i) (Fin.cases q (Fin.cases (v (A r 1))
        (fun _ : Fin 1=>v (A t 1))) j)=0) ((P.pk t).Wval i) ?_ j
      intro j
      exact Fin.cases (motive:=fun j=>dot (P.W0 i) (Fin.cases (v (A r 1)) (fun _ : Fin 1=>v (A t 1)) j)=0)
        (norms _ (ag r 1) i) (fun _=>norms _ (ag t 1) i) j
    have E₄I : CoordinateIndependent E₄ := AwgnFieldProjection.independent_orthogonal_join _ _
      EInd (one_row_independent_of_positive _ dp) (fun i _=>ED i)
    have E₄W i j : dot (P.W0 i) (E₄ j)=0 :=
      Fin.addCases (motive:=fun j=>dot (P.W0 i) (E₄ j)=0)
        (fun j=>by simpa only [E₄,AwgnFieldProjection.joinVectors,Fin.addCases_left] using nE i j)
        (fun _=>by simpa only [E₄,AwgnFieldProjection.joinVectors,Fin.addCases_right,V₁] using norms _ dg i) j
    have mg i : M i∈base := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>M i∈base)
      (fun j=>by simpa only [M,Fin.addCases_left] using ag r j)
      (fun j=>by simpa only [M,Fin.addCases_right] using ag t j) i
    have md Y (yr : ∀ j,Y≠A r j) (yt : ∀ j,Y≠A t j) i : Y≠M i :=
      Fin.addCases (m:=2) (n:=2) (motive:=fun i=>Y≠M i)
        (fun j=>by simpa only [M,Fin.addCases_left] using yr j)
        (fun j=>by simpa only [M,Fin.addCases_right] using yt j) i
    have g5 i : A₅ i∈base := Fin.addCases (m:=4) (n:=1) (motive:=fun i=>A₅ i∈base)
      (fun j=>by simpa only [A₅,append_reserved_owner_left] using mg j)
      (fun j=>by simpa only [A₅,append_reserved_owner_right] using dg) i
    have dis5 Y (yr : ∀ j,Y≠A r j) (yt : ∀ j,Y≠A t j) (yd : Y≠D) i : Y≠A₅ i :=
      Fin.addCases (m:=4) (n:=1) (motive:=fun i=>Y≠A₅ i)
        (fun j=>by simpa only [A₅,append_reserved_owner_left] using md _ yr yt j)
        (fun j=>by simpa only [A₅,append_reserved_owner_right] using yd) i
    have i5 : Function.Injective A₅ := append_reserved_owner_injective _ _
      (fin_join_injective_disjoint (A r) (A t) (ai r) (ai t) (dis _ _ rt)) (fun j=>Ne.symm (md _ (da r) (da t) j))
    have Dzero := Lψ _ _ (P.iw D dg)
    rw [dz] at Dzero
    have deficit := nested_fine_macro_deficit_limit G (fun t=>Zψ t D) Q (fun t=>Zψ t D)
      gQ (fun t=>inv t D) K vlim (v D)
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      q0 Dzero qL (fun j=>Lψ _ _ (P.iv D dg j)) rel
    have anti : vlim=(fun j=> -(coordinates V₁ (fun _=>c) j)) := by
      funext j
      unfold coordinates
      simp only [V₁,vlim,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    obtain ⟨J,θ,θp,θm,θrate,θprobe⟩ := multistage_regular_exact_retune_from_actual_rates Wψ P.W0 geo.1
      (fun i j=>Lψ _ _ (P.WL i j)) E V₁ E₄I E₄W Zψ P.o gGood M D₁ g5 i5 sψ gQ g K P.H P.Q P.Sa P.Ga
      fψ (fun t=>sp _) gp (fun t=>compact_weight_positive _ _) gap γ Cal γp γm cRoom vlim
      (fun _=>c) (fun _=> -(dot vlim (v D))) (fun _=>cp) anti cL
      (fun _ j=>Lψ _ _ (P.iv D dg j)) (fun _=>Dzero) glob (fun _=>deficit) sRoom rates
    let η := fun t=>t+J
    have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
    let ρ := fun t=>ψ (η t)
    have rs := strict_steps_compose_sequences ψ η ps es
    let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
    let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o gGood s K P.H P.Q P.Sa P.Ga ρ rs P.frame
    let pc := fun k=>(P.pk (ix k)).rebase ρ rs
    obtain ⟨_,_,_,ray,_,_⟩ := P.opposed_pair_halfplane ag dis fg fi fd az l lp lz D dg dz dp da df EI DE
      r t rz tz ab
    have span x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E₄ i) x=0)
        (xB : ∀ i j,dot (v (B i j)) x=0) : x=(fun _=>0) := by
      have x0 (i : Fin 5) : dot (v (A i 1)) x=0 := by
        rcases spare_three_of_five_coversSevenResidual r t i rt with h|h|⟨k,h⟩
        · rw [h];exact xE 1
        · rw [h];exact xE 2
        · rw [h];exact xB k 1
      have dq : dot q x=0 := xE 0
      have dx : dot x (v D)=0 := (dot_comm _ _).trans (xE 3)
      obtain ⟨z,z0,eq⟩ := ray x xW x0 dq (by rw [dx];exact AwgnFieldToolkit.le_refl)
      have Q : x=(fun j=>(-z)*v D j) := funext (fun j=>by rw [eq];grind only)
      rw [Q,dot_scale_left_real] at dx
      have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot (v D) (v D)≠0 by grind only)
      have A := congrArg (fun x:R=>x*(1/dot (v D) (v D))) dx
      funext j
      rw [eq]
      grind only
    have pb0 (k : Fin 3) j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ρ t) ((P.pk (ix k)).p i))
        ((P.pk (ix k)).h (ρ t)) (coordinates (fun u=>Z (ρ t) (A (ix k) u)) ((P.pk (ix k)).α (ρ t))) j) 0 := by
      have H := recovery_limit_when_weight_positive _ _ _ _ (kp _ (kr k) (kt k)) ((P.pk (ix k)).weightL) ((P.pk (ix k)).valL j)
      have D : (P.pk (ix k)).val j/(P.pk (ix k)).weight=0 := by rw [Bz k];grind only
      rw [D] at H
      exact Lρ _ _ H
    obtain ⟨δ,ds,last⟩ := antipodal_family_with_zero_merge_target_edges_universalResidual (fun t=>P.W (ρ t)) P.W0
      (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o gGood (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga
      (fun t=>sp _) fρ A₅ g5 i5 θ θp θm θrate E₄ B (fun k=>ag (ix k))
      (fun k j=>dis5 _ (dis _ _ (kr k) j) (dis _ _ (kt k) j) (Ne.symm (da (ix k) j)))
      (fun j i h=>dis _ _ (fun e=>h (ixI e))) v ω (fun k=>az (ix k)) (fun k=>l (ix k))
      (fun k=>lp (ix k)) (fun k=>lz (ix k)) span pc pb0 F fg
      (fun i=>dis5 _ (fd i r) (fd i t) (Ne.symm (df i))) (fun i k=>fd i (ix k))
      (fun i j=>by simpa only [Fz] using Lρ _ _ (P.yf i j)) θprobe
      (fun D hd=>Lρ _ _ (P.iw D hd)) (fun D hd j=>Lρ _ _ (P.iv D hd j))
    have sz : (3+f)+1=4+f := by omega
    exact ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,(fun t=>θ (δ t)),
      (fun t i=>le_of_lt (θp _ i)),(fun t=>θm _),by simpa only [pc,PairCoveringCompactOnUniversalResidual.rebase,sz] using last⟩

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
