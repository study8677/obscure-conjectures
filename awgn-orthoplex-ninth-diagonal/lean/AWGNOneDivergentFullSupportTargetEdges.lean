import AWGNThreeHeavyNormalProbeSpan
import AWGNPairRegularFullSupportFixedProbesReady
import AWGNSimplexWithZeroMergeTargetEdges
import AWGNPhysicalPairFullDensityRoom
import AWGNPairCoveringOverlapScores
import AWGNMultistageRegularFullHead

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem one_divergent_full_support_target_edges {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B D : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : ∀ i,good (D i)) (fg : ∀ i,good (F i))
    (inj : Function.Injective (pairRegularSites A D))
    (ba : ∀ i j,B i≠A j) (bd : ∀ i j,B i≠D j)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fd : ∀ i j,F i≠D j)
    (da : ∀ i j,D i≠A j)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0) (dz : ∀ i,ω (D i)=0)
    (pa : PairCoveringCompactOnFour W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (aC : R) (aCp : 0<aC) (oppA : ∀ j,v (A 1) j= -(aC*v (A 0) j))
    (lB : Fin 2→R) (lpB : ∀ i,0<lB i) (lzB : coordinates (fun j=>v (B j)) lB=(fun _=>0))
    (wa : pa.weight=0) (wb : 0<pb.weight) (vb : pb.val=(fun _=>0))
    (c : Fin 2→R) (cp : ∀ i,0<c i) (ant : pa.val=(fun j=> -(coordinates (fun i=>v (D i)) c j)))
    (aP : 0<dot (v (A 0)) (v (A 0))) (bP : 0<dot (v (B 0)) (v (B 0)))
    (dI : CoordinateIndependent (fun i=>v (D i)))
    (ab : dot (v (A 0)) (v (B 0))=0) (aD : ∀ i,dot (v (A 0)) (v (D i))=0)
    (bD : ∀ i,dot (v (B 0)) (v (D i))=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ α : Nat→Fin 4→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      HasTargetDotEdges (f+2) (fun t=>Fin.cases (coordinates (fun i=>Z (σ t) (pairRegularSites A D i)) (α t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) (fun i=>Z (σ t) (F i)))) := by
  intro inv invL vL
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let hw := fr.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have av : ∃ j,pa.val j≠0 := by
    classical
    by_cases H : ∃ j,pa.val j≠0
    · exact H
    · have V : pa.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := pa.mass
      rw [wa,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  let C0 := fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))
  let C : Fin 3→Fin (n+4)→R := Fin.cases C0 (fun i=>v (D i))
  have eC : C0=(fun j=>(1/dot (v (A 0)) (v (A 0)))*v (A 0) j) := by funext j;dsimp [C0];grind only
  have cP : 0<dot C0 C0 := by
    have J := inverse_positive_of_positive _ aP
    rw [eC,dot_scale_right_real,dot_scale_left_real]
    exact mul_pos J (mul_pos J aP)
  have cD i : dot C0 (v (D i))=0 := by rw [eC,dot_scale_left_real,aD,AwgnFieldToolkit.mul_zero]
  have cI : CoordinateIndependent C := append_singleton_orthogonal_basis_general (fun i=>v (D i)) C0 dI cP cD
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have nor D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 D dg _ (fun t=>inv t D) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vL D dg) i
  have Cw i j : dot (W0 i) (C j)=0 := by
    refine Fin.cases (motive:=fun j=>dot (W0 i) (C j)=0) ?_ (fun j=>nor _ (dg j) i) j
    change dot (W0 i) C0=0
    rw [eC,dot_scale_right_real,nor _ (ag 0),AwgnFieldToolkit.mul_zero]
  have bC i : dot (C i) (v (B 0))=0 := by
    refine Fin.cases (motive:=fun i=>dot (C i) (v (B 0))=0) ?_ (fun i=>?_ ) i
    · change dot C0 (v (B 0))=0
      rw [eC,dot_scale_left_real,ab,AwgnFieldToolkit.mul_zero]
    · exact (dot_comm _ _).trans (bD i)
  have span x (xW : ∀ i,dot (W0 i) x=0) (xc : ∀ i,dot (C i) x=0) (xb : ∀ i,dot (v (B i)) x=0) : x=(fun _ : Fin (n+4)=>0) :=
    three_heavy_with_transverse_probe_span W0 geom.1 C cI Cw (v (B 0)) bP (nor _ (bg 0)) bC x xW xc (xb 0)
  have basePacket : normalizedPhysicalPairPacket W hw (fun i j=>Z i (A j)) s pa.α w (v (A 0)) pa.val :=
    ⟨pa.ap,physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag
      pa.p pa.h pa.α pa.ap pa.am w wp (fun i=>v (A i)) pa.val av pa.Wval aC aCp oppA aP pa.side pa.sideL
      (fun i=>vL _ (ag i)) pa.valL pa.sideOrth⟩
  have zR i : RealConverges (fun t=>s t/inv t (D i)) 0 := by
    have E t : s t/inv t (D i)=s t*centroidRawProfile (Z t (D i)) := by
      have M : inv t (D i)*centroidRawProfile (Z t (D i))=1 := compact_weight_profile_mass _ _
      have nz : inv t (D i)≠0 := by have H:=compact_weight_positive (fun _ : Fin 1=>Z t (D i)) 0;change 0<inv t (D i) at H;grind only
      have P := div_mul_cancel (a:=s t) nz
      have Q := div_mul_cancel (a:=1) nz
      grind only
    simpa only [E] using fr.1 _ (dg i)
  have proj i := raw_normal_compact_limit_preserved W W0 hw geom.1 WL (fun t=>Z t (D i))
    (fun t=>inv t (D i)) (v (D i)) (nor _ (dg i)) (vL _ (dg i))
  obtain ⟨J,α,αp,αm,rate,probe⟩ := physical_pair_regular_full_support_fixed_probes_ready W W0 Z o good
    A D ag dg inj s w pa.major pa.α (fun t i=>inv t (D i)) K H Q S G K0 fr sp wp
    (fun _ _=>compact_weight_positive _ _) pa.am (v (A 0)) pa.val (fun i=>v (D i)) c cp ant cI
    pa.major0 pa.majorN pa.majorL sL (by simpa only [id,wa] using pa.weightL)
    (fun i=>by rw [←dz];exact invL _ (dg i)) zR (fun i=>vL _ (dg i)) basePacket P pa.valL
    (fun i=>covering_pair_external_relative pa (D i) (dg i) (da i)) proj
  let A' := pairRegularSites A D
  have gm i : good (A' i) := by
    refine Fin.addCases (m:=2) (n:=2) (motive:=fun i=>good (A' i)) ?_ ?_ i
    · intro j
      change good (pairRegularSites A D (pairRegularA j))
      simpa only [pairRegular_A] using ag j
    · intro j
      change good (pairRegularSites A D (pairRegularB j))
      simpa only [pairRegular_B] using dg j
  have dis U (ua : ∀ i,U≠A i) (ud : ∀ i,U≠D i) j : U≠A' j := by
    refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>U≠A' j) ?_ ?_ j
    · intro j
      change U≠pairRegularSites A D (pairRegularA j)
      simpa only [pairRegular_A] using ua j
    · intro j
      change U≠pairRegularSites A D (pairRegularB j)
      simpa only [pairRegular_B] using ud j
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let fτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let pb' := pb.rebase τ ts
  have B0 j : RealConverges (fun t=>orthogonalResidual (fun i=>W t (pb.p i)) (pb.h t)
      (coordinates (fun i=>Z t (B i)) (pb.α t)) j) 0 := by
    have w := recovery_limit_when_weight_positive _ _ _ _ wb pb.weightL (pb.valL j)
    simpa only [id,vb,show (0:R)/pb.weight=0 by grind only] using w
  obtain ⟨σ,ss,E⟩ := simplex_with_zero_merge_target_edges (fun t=>W (τ t)) W0 (fun i j=>L _ _ (WL i j))
    (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G (fun t=>sp _) fτ A' gm inj α αp αm rate C B bg
    (fun i=>dis _ (ba i) (bd i)) v ω bz lB lpB lzB span pb' (fun j=>L _ _ (B0 j)) F fg
    (fun i=>dis _ (fa i) (fd i)) fb (fun i j=>L _ _ (F0 i j)) probe
    (fun D dg=>L _ _ (invL D dg)) (fun D dg j=>L _ _ (vL D dg j))
  exact ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,fun t=>α (σ t),fun t=>αp _,fun t=>αm _,E⟩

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
