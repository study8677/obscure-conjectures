import AWGNPhysicalDoubleHistoryGuardFamilyCalibrated
import AWGNHistoryPreparedSingleSpareTerminalSevenResidual
import AWGNCenteredCoverRawSiteCalibration
import AWGNPhysicalDoubleHistoryGuardFamilyRetune
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNThreeSimplexesSecondSingletonOnHeadClosed
import AWGNNestedMacroCrossDeficitDominates
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem historical_centered_head_guard_family_with_spare_terminal_seven_height_eight {m n a b h k f c : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin h→Fin (n+7)→R} {F : Fin k→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (rates : CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v P)
    (pick : Fin k→Fin b) (pickEq : ∀ i,F i=v (B (pick i)))
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (sep : ∀ i j,A i≠B j)
    (D : Fin c→CentroidBlock m) (dg : ∀ k,D k∈base) (dz : ∀ k,ω (D k)=0)
    (da : ∀ k i,D k≠A i) (db : ∀ k j,D k≠B j) (di : Function.Injective D) (j₀ : Fin a) (j₁ : Fin b)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (uD : Fin c→R) (rp : 0<r) (cp : ∀ k,0<uD k)
    (az : PA.weight=0) (bz : P.weight=0)
    (opp : PA.val=(fun j=> -(r*P.val j+coordinates (fun k=>v (D k)) uD j)))
    (an : ∃ j,PA.val j≠0)
    (ei : CoordinateIndependent (joinVectors (Fin.cases P.val (joinVectors E F)) (fun k=>v (D k))))
    (ew : ∀ i j,dot (W0 i) (joinVectors (Fin.cases P.val (joinVectors E F)) (fun k=>v (D k)) j)=0)
    (S₀ : CentroidBlock m) (sg : S₀∈base) (sz : ω S₀=0)
    (sa : ∀ i,S₀≠A i) (sb : ∀ i,S₀≠B i) (sd : ∀ i,S₀≠D i)
    (sI : CoordinateIndependent (fun _ : Fin 1=>v S₀))
    (sE : ∀ j,dot (joinVectors (Fin.cases P.val (joinVectors E F)) (fun k=>v (D k)) j) (v S₀)=0)
    (dim : ((h+k)+1)+c+0+1=7)
    (Y : Fin f→CentroidBlock m) (yg : ∀ i,Y i∈base)
    (ya : ∀ i j,Y i≠A j) (yb : ∀ i j,Y i≠B j) (yd : ∀ i k,Y i≠D k) (sy : ∀ i,S₀≠Y i)
    (y : Fin f→Fin (n+7)→R)
    (yL : ∀ i j,RealConverges (fun t=>Z t (Y i) j) (y i j))
    (ey : ∀ i j,dot (joinVectors (Fin.cases P.val (joinVectors E F)) (fun k=>v (D k)) i) (y j)=0) :
    OneMacroTerminalSevenResidual base Z Y (f+1) := by
  let σ₀ := σ
  let τ₀ := fun t=>L.σ (σ₀ t)
  let hw := fr.2.2.2.2.2.2.2.1
  have ts₀ := strict_steps_compose_sequences L.σ σ₀ L.ss ss
  let Lτ₀ := fun (s : Nat→R) (r : R) (H : RealConverges s r)=>limit_along_strict_steps s r H τ₀ ts₀
  let ι := fun t a=>compactSiteWeight (fun _ : Fin 1=>Z (τ₀ t) (B a)) 0
  let rd := fun t a=>orthogonalResidual (W (τ₀ t)) (hw (τ₀ t)) (Z (τ₀ t) (B a))
  obtain ⟨δ,ds,w,wp,gapB,srB,cal,calL,gb⟩ := centered_cover_site_calibration_on_subsequence
    (fun t=>s (τ₀ t)) (fun t=>rates.w (τ₀ t)) (fun t=>rates.wp (τ₀ t)) (Lτ₀ _ _ (bz ▸ rates.wl))
    (fun t=>sp (τ₀ t)) (fun t=>P.α (τ₀ t)) ι (fun t i=>P.ap (τ₀ t) i)
    (fun t=>P.am (τ₀ t)) (fun _ _=>compact_weight_positive _ _)
    (fun i=>Lτ₀ _ _ (rates.fine i)) (fun i=>Lτ₀ _ _ (rates.scaleRoom i)) rd F pick
    (fun i j=>by rw [pickEq i];exact Lτ₀ _ _ (rates.rawScaledL (pick i) j))
    (j₁)
  let σ := fun t=>σ₀ (δ t)
  have ss : StrictSteps σ := strict_steps_compose_sequences σ₀ δ ss ds
  let PA := PA.along δ ds
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
  let PC := P.rebase τ ts
  let PB := PC.asPrepared (fun t=>sp (τ t))
  let V := fun t=>coordinates (fun j=>Z (τ t) (B j)) (PC.α t)
  let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
  let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.p j)) (PB.hp t) (V t)
  have rel := two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o (fun D=>D∈base)
    (fun t=>s (τ t)) (fun t=>sp (τ t)) K S A B bg (fun i j=>Ne.symm (sep j i))
    (fun t=>L.θ (σ t)) PC.α (fun t i=>le_of_lt (PC.ap t i)) PC.am PA.block PB
  let good := fun D=>D∈base
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>RA t) 0
  let u := fun t=>rates.w (τ t)
  let g := fun t=>L.g (σ t)
  let tail := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h σ ss
  obtain ⟨i,ni⟩ := an
  have gap := vanishing_to_nonzero_scale_ratio
    (fun t=>orthogonalResidual (W (τ t)) (hw (τ t)) (U t) i) g κ (PA.val i) ni
    (fun _=>compact_weight_positive _ _) (tail _ _ (L.small i)) (PA.global i)
  have room (T : Nat→Nat) (r : Nat→R) (l : Nat→R)
      (old : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (r t/l t)≤C) (ts : StrictSteps T) :
      ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (r (T t)/l (T t))≤C := by
    obtain ⟨C,C0,N,f⟩ := old
    exact ⟨C,C0,N,fun t ht=>f _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id T ts t))⟩
  have ga i j := room σ _ _ (L.cRoom i j) ss
  let Lτ := fun (Y : Nat→R) (d : R) (h : RealConverges Y d)=>limit_along_strict_steps Y d h τ ts
  have u0 : RealConverges u 0 := Lτ _ _ (bz ▸ rates.wl)
  have bl i : RealConverges (fun t=>u t*RB t i) (P.val i) := Lτ _ _ (rates.ownMacroL i)
  have neg := nested_fine_macro_deficit_limit U V RA RB κ u K PA.val P.val
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (rates.wp _))
    (az ▸ PA.limW) u0 PA.limV bl rel
  let gD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (D k)) 0
  have gL k : RealConverges (fun t=>gD t k) 0 := dz k ▸ iw _ (dg k)
  have gpos t k : 0<gD t k := compact_weight_positive _ _
  have sLg k : RealConverges (fun t=>s t/gD t k) 0 := by
    have eq t : s t/gD t k=s t*centroidRawProfile (Z t (D k)) := by
      have h : gD t k*centroidRawProfile (Z t (D k))=1 := compact_weight_profile_mass _ _
      have a := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show gD t k≠0 by have p:=gpos t k;grind only)
      have b := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show gD t k≠0 by have p:=gpos t k;grind only)
      grind only
    simpa only [eq] using fr.1 _ (dg k)
  have defA k := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (D k)) RA (fun t=>Z (τ t) (D k))
    κ (fun t=>gD (τ t) k) K PA.val (v (D k)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (gpos _ k)) (az ▸ PA.limW) (Lτ _ _ (gL k)) PA.limV (fun j=>Lτ _ _ (iv _ (dg k) j))
    (PA.block.external_relative _ (dg k) (da k))
  have defB k := nested_fine_macro_deficit_limit V (fun t=>Z (τ t) (D k)) RB (fun t=>Z (τ t) (D k))
    u (fun t=>gD (τ t) k) K P.val (v (D k)) (fun _=>le_of_lt (rates.wp _))
    (fun _=>le_of_lt (gpos _ k)) u0 (Lτ _ _ (gL k)) bl (fun j=>Lτ _ _ (iv _ (dg k) j))
    (PB.external_relative _ (dg k) (db k))
  let AA := fun t i=>Z (τ t) (A i)
  let BB := fun t i=>Z (τ t) (B i)
  let CC := fun t k=>Z (τ t) (D k)
  let ar := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (AA t i)
  let br := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (BB t i)
  let cr := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (CC t i)
  have ae t : coordinates (ar t) (L.θ (σ t))=orthogonalResidual (W (τ t)) (hw (τ t)) (U t) := by
    unfold U ar AA
    rw [weighted_projection_residual_commute]
  let probes : Fin (((h+k)+1)+c)→Fin (n+7)→R := joinVectors (Fin.cases P.val (joinVectors E F)) (fun k=>v (D k))
  have WD j i : dot (W0 i) (v (D j))=0 := by
    simpa only [probes,joinVectors,Fin.addCases_right] using ew i (Fin.natAdd ((h+k)+1) j)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have rawD j := raw_normal_compact_limit_preserved (fun t=>W (τ t)) W0 (fun t=>hw (τ t)) geo.1
    (fun i j=>Lτ _ _ (WL i j)) (fun t=>CC t j) (fun t=>gD (τ t) j) (v (D j)) (WD j) (fun i=>Lτ _ _ (iv _ (dg j) i))
  let cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have defCC a b (ne : a≠b) := nested_fine_macro_deficit_limit (fun t=>CC t a) (fun t=>CC t b)
    (fun t=>CC t a) (fun t=>CC t b) (fun t=>gD (τ t) a) (fun t=>gD (τ t) b) K (v (D a)) (v (D b))
    (fun _=>le_of_lt (gpos _ a)) (fun _=>le_of_lt (gpos _ b)) (Lτ _ _ (gL a)) (Lτ _ _ (gL b))
    (fun j=>Lτ _ _ (iv _ (dg a) j)) (fun j=>Lτ _ _ (iv _ (dg b) j))
    ⟨(fun t=>cap _ _ _ (dg a) (dg b) (fun h=>ne (di h))),(fun _=>0),(fun _=>0),
      (fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),limit_const 0,limit_const 0,
      (fun t=>by unfold realAbs;split <;> grind only)⟩
  have brate := covered_raw_within_rate (fun t a=>Z t (B a)) P.α s P.major K K0
    P.ap P.major0 P.majorN
    (fun t i j ne=>cap _ _ _ (bg i) (bg j) (fun e=>ne (bi e))) P.majorL
  obtain ⟨J,θ,θp,θm,rate,probe,gh,Cal,ghp,van,sr,cr0,cl0⟩ := multistage_double_history_guard_family_calibrated_retune_from_actual_rates E F P.val (fun k=>v (D k)) ei
    AA BB CC ar br cr (fun t=>s (τ t)) κ g u w (fun t=>gD (τ t)) K r (-(dot PA.val P.val)) uD
    (fun k=> -(dot PA.val (v (D k)))) (fun k=> -(dot P.val (v (D k)))) (fun a b=> -(dot (v (D a)) (v (D b)))) (fun t=>sp (τ t)) rp cp
    (fun t=>L.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun t=>rates.wp (τ t))
    wp (fun _ k=>gpos _ k) gap gapB j₀ (fun t=>L.θ (σ t)) PC.α
    (fun t=>L.Cal (σ t)) cal
    (fun t=>L.tp (σ t)) (fun t=>L.tm (σ t)) PC.ap PC.am
    ga gb (fun i j=>tail _ _ (L.cL i j)) (fun j=>Lτ _ _ (rates.macroL j))
    calL rawD
    (fun j=>by
      have h : RealConverges (fun t=>κ t*orthogonalResidual (W (τ t)) (hw (τ t)) (U t) j) (PA.val j) := PA.global j
      have op : PA.val=(fun l=> -(r*P.val l+coordinates (fun k=>v (D k)) uD l)) := opp
      rw [congrFun op j] at h
      simpa only [ae] using h)
    (fun i=>tail _ _ (L.sr i)) srB (fun k=>Lτ _ _ (sLg k))
    (fun t i j ne=>cap _ _ _ (ag i) (ag j) (fun h=>ne (ai h)))
    (fun t i j ne=>cap _ _ _ (bg i) (bg j) (fun h=>ne (bi h)))
    (fun t i j=>cap _ _ _ (ag i) (bg j) (sep i j))
    (fun t i k=>cap _ _ _ (ag i) (dg k) (Ne.symm (da k i)))
    (fun t j k=>cap _ _ _ (bg j) (dg k) (Ne.symm (db k j)))
    (fun t a b ne=>cap _ _ _ (dg a) (dg b) (fun h=>ne (di h)))
    (fun i j=>tail _ _ (L.rate i j)) (fun i j=>Lτ _ _ (brate i j)) neg defA defB defCC
  let M := entryJoin3 A B D
  let η := fun t=>τ (t+J)
  have es : StrictSteps η := strict_steps_compose_sequences τ _ ts (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  have lift {X Y : Type} (f : X→Y) (A : Fin a→X) (B : Fin b→X) (C : Fin c→X) :
      (fun i=>f (entryJoin3 A B C i))=entryJoin3 (fun i=>f (A i)) (fun i=>f (B i)) (fun i=>f (C i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>f (entryJoin3 A B C i)=entryJoin3 (fun i=>f (A i)) (fun i=>f (B i)) (fun i=>f (C i)) i) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun i=>f (entryJoin3 A B C (Fin.castAdd c i))=
        entryJoin3 (fun i=>f (A i)) (fun i=>f (B i)) (fun i=>f (C i)) (Fin.castAdd c i)) ?_ ?_ i
      · intro i;simp only [entryJoin3_left]
      · intro i;simp only [entryJoin3_middle]
    · intro i;simp only [entryJoin3_right]
  have eq t : (fun i=>Z (η t) (M i))=entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) := lift _ _ _ _
  have eqR t : (fun i=>orthogonalResidual (W (η t)) (hw (η t)) (Z (η t) (M i)))=entryJoin3 (ar (t+J)) (br (t+J)) (cr (t+J)) :=
    lift (fun D=>orthogonalResidual (W (η t)) (hw (η t)) (Z (η t) D)) A B D
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint A B ai bi sep)
    di (fun i k=>Fin.addCases (motive:=fun i=>Fin.addCases A B i≠D k)
      (fun j=>by simpa only [Fin.addCases_left] using Ne.symm (da k j))
      (fun j=>by simpa only [Fin.addCases_right] using Ne.symm (db k j)) i)
  have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (Fin.addCases (motive:=fun i=>good (M (Fin.castAdd c i)))
      (fun j=>by simpa only [M,entryJoin3_left] using ag j)
      (fun j=>by simpa only [M,entryJoin3_middle] using bg j))
    (fun k=>by simpa only [M,entryJoin3_right] using dg k) i
  have yf k i : Y k≠M i := Fin.addCases (motive:=fun i=>Y k≠M i)
    (Fin.addCases (motive:=fun i=>Y k≠M (Fin.castAdd c i))
      (fun j=>by simpa only [M,entryJoin3_left] using ya k j)
      (fun j=>by simpa only [M,entryJoin3_middle] using yb k j))
    (fun j=>by simpa only [M,entryJoin3_right] using yd k j) i
  have θrate i j : RealConverges (fun t=>s (η t)*s (η t)*zeroSelfDeficit (fun i=>Z (η t) (M i)) K i j*θ t j/θ t i) 0 := by
    simpa only [eq,η] using rate i j
  have θprobe t i : dot (probes i) (orthogonalResidual (W (η t)) (hw (η t)) (coordinates (fun i=>Z (η t) (M i)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute,eqR]
    exact probe t i
  have hf i : S₀≠M i := Fin.addCases (motive:=fun i=>S₀≠M i)
    (Fin.addCases (motive:=fun i=>S₀≠M (Fin.castAdd c i))
      (fun j=>by simpa only [M,entryJoin3_left] using sa j)
      (fun j=>by simpa only [M,entryJoin3_middle] using sb j))
    (fun j=>by simpa only [M,entryJoin3_right] using sd j) i
  have van' j : RealConverges (fun t=>gh t*orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (M i)) (θ t)) j) 0 := by
    have Eq t : orthogonalResidual (W (η t)) (hw (η t)) (coordinates (fun i=>Z (η t) (M i)) (θ t))=
        coordinates (entryJoin3 (ar (t+J)) (br (t+J)) (cr (t+J))) (θ t) := by
      rw [weighted_projection_residual_commute,eqR]
    simpa only [Eq] using van j
  have cl' i j : RealConverges (fun t=>coordinates
      (fun l=>orthogonalResidual (W (η t)) (hw (η t)) (Z (η t) (M l))) (Cal t i) j) (probes i j) := by
    simpa only [eqR,probes] using cl0 i j
  have done := history_prepared_single_spare_terminalSevenResidual (budget:=0) W W0 WL Z o s K H Q S G fr iw iv M
    (by have H:=j₀.isLt;omega) mg mi S₀ sg hf sz Y yg yf sy probes ei ew sE sI y yL ey sp dim
    η es θ θp θm θrate θprobe gh Cal ghp van' sr cr0 cl'
  simpa only [show 1+f-0=f+1 by omega] using done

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
