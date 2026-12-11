import AWGNActivatedSimplexHeadRetunePreservesHistorySeven
import AWGNAlignedTwoHistoricalSpareCompleteSevenHeightEight
import AWGNHistoricalAlignedReindexSix
import AWGNPreparedGuardSponsorRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem aligned_historical_absorb_guard_family_with_spare_seven_height_eight {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {T : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (L' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (time : ∀ t,L'.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn L' W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (D : Fin 1→CentroidBlock m) (dg : ∀ k,D k∈base) (dz : ∀ k,ω (D k)=0)
    (da : ∀ k i,D k≠A i) (db : ∀ k i,D k≠B i)
    (DI : CoordinateIndependent (fun k=>v (D k))) (di : Function.Injective D)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ k i,D k≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (S₀ : CentroidBlock m) (sg : S₀∈base) (sz : ω S₀=0) (sv : ∃ j,v S₀ j≠0)
    (sa : ∀ j,S₀≠A j) (sb : ∀ j,S₀≠B j) (sd : ∀ k,S₀≠D k) (sf : ∀ i,S₀≠F i)
    (ES : ∀ i,dot (E i) (v S₀)=0) (TS : ∀ i,dot (T i) (v S₀)=0) (DS : ∀ k,dot (v (D k)) (v S₀)=0)
    (dim : e+h+1=5) (EI : CoordinateIndependent E) (TI : CoordinateIndependent T)
    (ET : ∀ i j,dot (E i) (T j)=0)
    (EW : ∀ i j,dot (W0 i) (E j)=0) (TW : ∀ i j,dot (W0 i) (T j)=0)
    (ED : ∀ i k,dot (E i) (v (D k))=0) (TD : ∀ i k,dot (T i) (v (D k))=0)
    (EY : ∀ i j,dot (E i) (y j)=0) (TY : ∀ i j,dot (T i) (y j)=0)
    (DY : ∀ k j,dot (v (D k)) (y j)=0)
    (EB : ∀ i,dot (E i) PB.val=0) (DB : ∀ k,dot (v (D k)) PB.val=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (β : Fin 1→R) (βp : ∀ k,0<β k) (wz : PA.weight=0) (opp : PA.val=(fun j=> -(coordinates (fun k=>v (D k)) β j)))
    (cross : ∀ {δ : Nat→Nat} (_ : StrictSteps δ) {α : Nat→Fin ((a+1)+1)→R}
      (_ : ∀ t i,0≤α t i) (_ : ∀ t,finSum (α t)=1) {u : R} {x : Fin (n+7)→R},
      PhysicalCompactTrace fr (Fin.addCases A D) (joinVectors E (fun k=>v (D k))) W0 ω v
        (fun t=>L.σ (σ (δ t))) α u x → ∀ j,dot (T j) x=0)
    (crossA : ∀ {δ : Nat→Nat} (_ : StrictSteps δ) {α : Nat→Fin (((a+1)+1)+1)→R}
      (_ : ∀ t i,0≤α t i) (_ : ∀ t,finSum (α t)=1) {u : R} {x : Fin (n+7)→R},
      PhysicalCompactTrace fr (appendReservedOwner (Fin.addCases (m:=a+1) (n:=1) A D) S₀)
        (joinVectors (joinVectors E (fun k=>v (D k))) (fun _ : Fin 1=>v S₀)) W0 ω v
        (fun t=>L.σ (σ (δ t))) α u x → ∀ j,dot (T j) x=0)
    (crossB : ∀ {δ : Nat→Nat} (_ : StrictSteps δ) {α : Nat→Fin ((b+1)+1)→R}
      (_ : ∀ t i,0≤α t i) (_ : ∀ t,finSum (α t)=1) {u : R} {x : Fin (n+7)→R},
      PhysicalCompactTrace fr (appendReservedOwner B S₀) (joinVectors T (fun _ : Fin 1=>v S₀)) W0 ω v
        (fun t=>L.σ (σ (δ t))) α u x → ∀ j,dot (joinVectors E (fun k=>v (D k)) j) x=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨ Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let M : Fin ((a+1)+1)→CentroidBlock m := Fin.addCases A D
  let V := fun k=>v (D k)
  let E' := joinVectors E V
  let U := fun t=>coordinates (fun k=>Z (τ t) (A k)) (L.θ (σ t))
  let pr := fun t=>orthogonalResidual (fun k=>W (τ t) (PA.block.p k)) (PA.block.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  let gD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (D k)) 0
  have xn : ∃ j,PA.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    have h := PA.mass
    rw [wz,E] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  have gL k : RealConverges (fun t=>gD t k) 0 := dz k ▸ iw _ (dg k)
  let Lτ := fun (u : Nat→R) (x : R) (p : RealConverges u x)=>limit_along_strict_steps u x p τ ts
  have deficit k := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (D k)) pr (fun t=>Z (τ t) (D k))
    w (fun t=>gD (τ t) k) K PA.val (V k) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (wz ▸ PA.limW) (Lτ _ _ (gL k))
    PA.limV (fun j=>Lτ _ _ (iv _ (dg k) j)) (PA.block.external_relative _ (dg k) (da k))
  obtain ⟨J,L₁,lt₁⟩ := activated_simplex_head_retune_preserves_history_seven W W0 WL Z o (fun D=>D∈base) s K H Q S G K0 sp fr
    A ag ai E EI EW L σ ss w (fun _=>compact_weight_positive _ _) v ω D dg da dz DI di ED PA.val xn β βp opp PA.global deficit iw iv
  let δ := fun t=>t+J
  have dss : StrictSteps δ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L₂ := L'.alongSixResidual (fun t=>σ (δ t)) (strict_steps_compose_sequences σ δ ss dss)
  have lt t : L₂.σ t=L₁.σ t := (time (σ (δ t))).trans (lt₁ t).symm
  let L₂' := L₂.withExactScheduleSix L₁.σ lt
  have mg j : M j∈base :=
    Fin.addCases (motive:=fun j=>M j∈base) (fun j=>by simpa only [M,Fin.addCases_left] using ag j)
      (fun k=>by simpa only [M,Fin.addCases_right] using dg k) j
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ ai di (fun j k=>Ne.symm (da k j))
  have sep X (Xa : ∀ j,X≠A j) (Xd : ∀ k,X≠D k) j : X≠M j :=
    Fin.addCases (motive:=fun j=>X≠M j) (fun j=>by simpa only [M,Fin.addCases_left] using Xa j)
      (fun k=>by simpa only [M,Fin.addCases_right] using Xd k) j
  obtain ⟨η,es,⟨P⟩⟩ := L₁.compactOn_some WL mg mi sp ω v iw iv
  let δη := fun t=>δ (η t)
  have des : StrictSteps δη := strict_steps_compose_sequences δ η dss es
  let QB : HistoricalCompactOn L₂' W0 ω v η := PB.reindexAlignedStageSix δη des
    (funext (fun t=>(lt (η t)).symm)) rfl
  have HX : PhysicalCompactTrace fr M E' W0 ω v (fun t=>L₁.σ (η t)) (fun t=>L₁.θ (η t)) P.weight P.val :=
    ⟨P.block,P.limW,P.limV,P.global,P.mass,P.orthW,P.orthE,P.polar⟩
  have HX' : PhysicalCompactTrace fr M E' W0 ω v (fun t=>τ (δη t)) (fun t=>L₁.θ (η t)) P.weight P.val := by
    rw [show (fun t=>τ (δη t))=(fun t=>L₁.σ (η t)) from funext (fun t=>(lt₁ (η t)).symm)]
    exact HX
  have HX_T := cross des (fun t j=>le_of_lt (L₁.tp (η t) j)) (fun t=>L₁.tm (η t)) HX'
  have dpT k j : dot (v (D k)) (T j)=0 := (dot_comm _ _).trans (TD j k)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
  have WD i k : dot (W0 i) (v (D k))=0 := geo.2.1 _ (dg k) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ (dg k)) i
  have E'I : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ EI
    DI ED
  have E'T i j : dot (E' i) (T j)=0 := Fin.addCases (motive:=fun i=>dot (E' i) (T j)=0)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using ET i j)
    (fun k=>by simpa only [E',V,joinVectors,Fin.addCases_right] using dpT k j) i
  have E'W i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using EW i j)
    (fun k=>by simpa only [E',V,joinVectors,Fin.addCases_right] using WD i k) j
  have E'Y i j : dot (E' i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (E' i) (y j)=0)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using EY i j)
    (fun k=>by simpa only [E',V,joinVectors,Fin.addCases_right] using DY k j) i
  have E'B i : dot (E' i) QB.val=0 := Fin.addCases (motive:=fun i=>dot (E' i) QB.val=0)
    (fun i=>by simp only [E',joinVectors,Fin.addCases_left];change dot (E i) PB.val=0;exact EB i)
    (fun k=>by simp only [E',V,joinVectors,Fin.addCases_right];change dot (v (D k)) PB.val=0;exact DB k) i
  let J0 := joinVectors E' T
  have join {x : Fin (n+7)→R} (p : ∀ i,dot (E' i) x=0) (q : ∀ i,dot (T i) x=0) i : dot (J0 i) x=0 :=
    Fin.addCases (motive:=fun i=>dot (J0 i) x=0)
      (fun i=>by simpa only [J0,joinVectors,Fin.addCases_left] using p i)
      (fun i=>by simpa only [J0,joinVectors,Fin.addCases_right] using q i) i
  have JW i j : dot (W0 i) (J0 j)=0 := (dot_comm _ _).trans
    (join (fun k=>(dot_comm _ _).trans (E'W i k)) (fun k=>(dot_comm _ _).trans (TW i k)) j)
  have E'S i : dot (E' i) (v S₀)=0 := Fin.addCases (motive:=fun i=>dot (E' i) (v S₀)=0)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using ES i)
    (fun i=>by simpa only [E',V,joinVectors,Fin.addCases_right] using DS i) i
  have hist (t : Nat) : L₁.σ (η t)=L.σ (σ (δη t)) := lt₁ (η t)
  refine aligned_two_historical_spare_complete_seven_height_eight L₁ L₂ lt η es P QB mg bg mi bi
    (fun j=>sep _ (ba j) (fun k=>Ne.symm (db k j))) S₀ sg sz (sep _ sa sd) sb sv F fg fi
    (fun j=>sep _ (fa j) (fun k=>Ne.symm (df k j))) fb sf y yl K0 E'I TI E'T (by omega)
    (AwgnFieldProjection.independent_orthogonal_join _ _ E'I TI E'T) JW
    (join P.orthE HX_T) (join E'B QB.orthE) (join E'S TS) (fun i j=>join (fun k=>E'Y k j) (fun k=>TY k j) i)
    WL sp iw iv ?_ ?_
  · intro κ ks α ap am u x tr
    have eq : (fun t=>L.σ (σ (δη (κ t))))=(fun t=>L₁.σ (η (κ t))) := funext (fun t=>(hist (κ t)).symm)
    exact crossA (strict_steps_compose_sequences δη κ des ks) ap am (Eq.mp (congrArg (fun sched=>PhysicalCompactTrace fr _ _ W0 ω v sched α u x) eq.symm) tr)
  · intro κ ks α ap am u x tr
    have eq : (fun t=>L.σ (σ (δη (κ t))))=(fun t=>L₁.σ (η (κ t))) := funext (fun t=>(hist (κ t)).symm)
    exact crossB (strict_steps_compose_sequences δη κ des ks) ap am (Eq.mp (congrArg (fun sched=>PhysicalCompactTrace fr _ _ W0 ω v sched α u x) eq.symm) tr)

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
