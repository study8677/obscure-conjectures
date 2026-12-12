import AWGNPairSingletonOrthogonalProperRoutes
import AWGNProbedRegularLineTerminalTargets
import AWGNPairRegularFirstActivationHistoricalProbes
import AWGNPhysicalPairFullDensityRoom
import AWGNPairCoveringOverlapScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem fixed_pair_singleton_orthogonal_terminal_closure {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D E : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (eg : good E)
    (ai : Function.Injective A) (da : ∀ i,D≠A i)
    (ba : ∀ i j,B i≠A j) (bd : ∀ i,B i≠D)
    (ea : ∀ i,E≠A i) (ed : E≠D)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0) (dz : ω D=0) (ez : ω E=0)
    (pa : PairCoveringCompactOnFour W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (cA : R) (cp : 0<cA) (opp : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (la : Fin 2→R) (lap : ∀ i,0<la i) (laz : coordinates (fun j=>v (B j)) la=(fun _=>0))
    (wa : pa.weight=0) (wb : 0<pb.weight)
    (r : R) (rp : 0<r) (bv : R) (bv0 : bv≤0) (bvE : pb.val=(fun j=>bv*v E j))
    (pv : ∀ j,pa.val j= -(r*v D j))
    (ep : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v D) (v D)) (eq : dot (v (A 0)) (v D)=0)
    (BP : 0<dot (v (B 0)) (v (B 0)))
    (AB : dot (v (A 0)) (v (B 0))=0) (BD : dot (v (B 0)) (v D)=0)
    (AE : dot (v (A 0)) (v E)=0) (BE : dot (v (B 0)) (v E)=0)
    (DE : dot (v D) (v E)=0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j,F i≠B j) (fi : Function.Injective F) (fd : ∀ i,F i≠D) (fe : ∀ i,F i≠E)
    (be : ∀ i,B i≠E)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v E j))
    (Epos : 0<dot (v E) (v E)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ((∃ γ : Nat→Fin 3→R,(∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
        HasTargetDotEdges (f+2) (fun t=>Fin.cases
          (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (γ t))
          (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) (fun i=>Z (σ t) (F i))))) ∨
       ∃ γ : Nat→Fin 4→R,(∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
        HasTargetDotEdges (f+2) (fun t=>Fin.cases
          (coordinates (fun i=>Z (σ t) (appendReservedOwner (appendReservedOwner A D) E i)) (γ t))
          (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) (fun i=>Z (σ t) (F i))))) := by
  intro inv invL vL
  let Ax : Fin 2→Fin (n+4)→R := Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0))
  let Ref := joinVectors Ax (fun _ : Fin 1=>v D)
  have AxI : CoordinateIndependent Ax := by
    change CoordinateIndependent (joinVectors (fun _ : Fin 1=>v (A 0)) (fun _ : Fin 1=>v (B 0)))
    exact AwgnFieldProjection.independent_orthogonal_join _ _
      (one_row_independent_of_positive _ ep) (one_row_independent_of_positive _ BP) (fun _ _=>AB)
  have AXD i : dot (Ax i) (v D)=0 := Fin.cases (motive:=fun i=>dot (Ax i) (v D)=0) eq (fun _=>BD) i
  have RI : CoordinateIndependent Ref := AwgnFieldProjection.independent_orthogonal_join _ _ AxI
    (one_row_independent_of_positive _ qp) (fun i _=>AXD i)
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have nor D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 D dg _ (fun t=>inv t D) (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vL D dg) i
  have RW i j : dot (W0 i) (Ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (Ref j)=0)
    (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases (nor _ (ag 0) i) (fun _=>nor _ (bg 0) i) a)
    (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact nor _ dg i) j
  have ER j : dot (Ref j) (v E)=0 := Fin.addCases (motive:=fun j=>dot (Ref j) (v E)=0)
    (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases AE (fun _=>BE) a)
    (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact DE) j
  have span x (xW : ∀ i,dot (W0 i) x=0) (Ao : dot (v (A 0)) x=0)
      (Dx : dot (v D) x=0) (Bx : ∀ i,dot (v (B i)) x=0) (Ex : dot (v E) x≤0) :
      ∃ c:R,c≤0 ∧ x=(fun j=>c*v E j) :=
    orthogonal_fixed_negative_ray W0 geom.1 Ref RI RW (v E) Epos (nor _ eg) ER x xW
      (fun j=>Fin.addCases (motive:=fun j=>dot (Ref j) x=0)
        (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases Ao (fun _=>Bx 0) a)
        (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact Dx) j) Ex

  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let hw := fr.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have av : ∃ j,pa.val j≠0 := by
    by_cases H : ∃ j,pa.val j≠0
    · exact H
    · have V : pa.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := pa.mass
      rw [wa,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  let C0 := fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))
  let C : Fin 2→Fin (n+4)→R := Fin.cases C0 (fun _ : Fin 1=>v D)
  have eC : C0=(fun j=>(1/dot (v (A 0)) (v (A 0)))*v (A 0) j) := by funext j;dsimp [C0];grind only
  have cP : 0<dot C0 C0 := by
    have J := inverse_positive_of_positive _ ep
    rw [eC,dot_scale_right_real,dot_scale_left_real]
    exact AwgnFieldToolkit.mul_pos J (AwgnFieldToolkit.mul_pos J ep)
  have cD : dot C0 (v D)=0 := by rw [eC,dot_scale_left_real,eq,AwgnFieldToolkit.mul_zero]
  have cI : CoordinateIndependent C := by
    change CoordinateIndependent (joinVectors (fun _ : Fin 1=>C0) (fun _ : Fin 1=>v D))
    exact AwgnFieldProjection.independent_orthogonal_join _ _
      (one_row_independent_of_positive _ cP) (one_row_independent_of_positive _ qp) (fun _ _=>cD)
  have Cw i j : dot (W0 i) (C j)=0 := by
    refine Fin.cases (motive:=fun j=>dot (W0 i) (C j)=0) ?_ (fun _=>nor _ dg i) j
    change dot (W0 i) C0=0
    rw [eC,dot_scale_right_real,nor _ (ag 0),AwgnFieldToolkit.mul_zero]
  have Ce j : dot (C j) (v E)=0 := by
    refine Fin.cases (motive:=fun j=>dot (C j) (v E)=0) ?_ (fun _=>DE) j
    change dot C0 (v E)=0
    rw [eC,dot_scale_left_real,AE,AwgnFieldToolkit.mul_zero]
  have Cb j : dot (C j) (v (B 0))=0 := by
    refine Fin.cases (motive:=fun j=>dot (C j) (v (B 0))=0) ?_ (fun _=>(dot_comm _ _).trans BD) j
    change dot C0 (v (B 0))=0
    rw [eC,dot_scale_left_real,AB,AwgnFieldToolkit.mul_zero]
  have basis : normalizedPhysicalPairPacket W hw (fun i j=>Z i (A j)) s pa.α w (v (A 0)) pa.val :=
    ⟨pa.ap,physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag
      pa.p pa.h pa.α pa.ap pa.am w wp (fun i=>v (A i)) pa.val av pa.Wval cA cp opp ep pa.side pa.sideL
      (fun i=>vL _ (ag i)) pa.valL pa.sideOrth⟩
  have zR : RealConverges (fun t=>s t/inv t D) 0 := by
    have E t : s t/inv t D=s t*centroidRawProfile (Z t D) := by
      have M : inv t D*centroidRawProfile (Z t D)=1 := compact_weight_profile_mass _ _
      have nz : inv t D≠0 := by have H:=compact_weight_positive (fun _ : Fin 1=>Z t D) 0;change 0<inv t D at H;grind only
      have P := AwgnFieldToolkit.div_mul_cancel (a:=s t) nz
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=1) nz
      grind only
    simpa only [E] using fr.1 _ dg
  have proj := raw_normal_compact_limit_preserved W W0 hw geom.1 WL (fun t=>Z t D)
    (fun t=>inv t D) (v D) (nor _ dg) (vL _ dg)
  have anti : pa.val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>r) j)) := by
    funext j
    rw [pv]
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  let A' := appendReservedOwner A D
  have Ag i : good (A' i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (A' i))
    (fun i=>by simpa only [A',append_reserved_owner_left] using ag i)
    (fun _=>by simpa only [A',append_reserved_owner_right] using dg) i
  have aj : Function.Injective A' := append_reserved_owner_injective A D ai (fun i=>Ne.symm (da i))
  obtain ⟨J,θ,pθ,mθ,rate,probe,g,gp,small,oldR,oldG,DD,dL,dR⟩ :=
    physical_pair_regular_first_activation_historical_probes W W0 Z o good A (fun _ : Fin 1=>D) ag (fun _=>dg) aj
      s w pa.major pa.α (fun t _=>inv t D) K H Q S G K0 fr sp wp (fun _ _=>compact_weight_positive _ _) pa.am
      (v (A 0)) pa.val (fun _ : Fin 1=>v D) (fun _=>r) (fun _=>rp) anti cI pa.major0 pa.majorN pa.majorL sL
      (by simpa only [wa,id] using pa.weightL) (fun _=>by rw [←dz];exact invL _ dg)
      (fun _=>zR) (fun _=>vL _ dg) (fun _ _=>compact_weight_profile_mass _ _) basis P pa.valL
      (fun _=>covering_pair_external_relative pa D dg da) (fun _=>proj)
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let fτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let pb' := pb.rebase τ ts
  let wτ := fτ.2.2.2.2.2.2.2.1
  have span' x (wx : ∀ i,dot (W0 i) x=0) (px : ∀ i,dot (C i) x=0) (bx : ∀ i,dot (v (B i)) x=0)
      (ex : dot (v E) x≤0) : ∃ c:R,c≤0 ∧ x=(fun j=>c*v E j) := by
    have H : dot C0 x=0 := px 0
    rw [eC,dot_scale_left_real] at H
    have N := AwgnFieldToolkit.div_mul_cancel (a:=1) (show dot (v (A 0)) (v (A 0))≠0 by grind only)
    have Q := congrArg (fun u:R=>u*dot (v (A 0)) (v (A 0))) H
    exact span x wx (by grind only) (px 1) bx ex
  let Jref := joinVectors C (fun _ : Fin 1=>v E)
  have JI : CoordinateIndependent Jref := AwgnFieldProjection.independent_orthogonal_join _ _ cI
    (one_row_independent_of_positive _ Epos) (fun i _=>Ce i)
  have JW i j : dot (W0 i) (Jref j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (Jref j)=0)
      (fun j=>by simpa only [Jref,joinVectors,Fin.addCases_left] using Cw i j)
      (fun _=>by simpa only [Jref,joinVectors,Fin.addCases_right] using nor _ eg i) j
  have JB j : dot (Jref j) (v (B 0))=0 :=
    Fin.addCases (motive:=fun j=>dot (Jref j) (v (B 0))=0)
      (fun j=>by simpa only [Jref,joinVectors,Fin.addCases_left] using Cb j)
      (fun _=>by simpa only [Jref,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans BE) j
  have terminal x (xn : ∀ i,dot (W0 i) x=0) (xc : ∀ i,dot (Jref i) x=0) (xb : ∀ i,dot (v (B i)) x=0) : x=(fun _=>0) :=
    three_heavy_with_transverse_probe_span W0 geom.1 Jref JI JW (v (B 0)) BP (nor _ (bg 0)) JB x xn xc (xb 0)
  obtain ⟨nr,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame (fun t=>W (τ t)) wτ o A'
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  have dis C (ca : ∀ i,C≠A i) (cd : C≠D) j : C≠A' j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>C≠A' j)
      (fun i=>by simpa only [A',append_reserved_owner_left] using ca i)
      (fun i=>by simpa only [A',append_reserved_owner_right] using cd) j
  obtain ⟨σ,ss,out⟩ := probed_regular_line_with_terminal_activation_targets
    (fun t=>W (τ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
    K H Q S G (fun t=>sp _) fτ A' Ag (fun _ _ h=>aj h) p loc pi po co hp θ pθ mθ rate C B bg
    (fun i=>dis _ (ba i) (bd i)) v ω bz la lap laz E eg (dis _ ea ed) ez span' pb' wb bv bv0 bvE F fg
    (fun i=>dis _ (fa i) (fd i)) fb fi coefF fn (fun i j=>L _ _ (fL i j)) Epos K0 geom.1 be fe
    g gp DD dR oldR oldG JI JW terminal probe dL small (fun D h=>L _ _ (invL D h)) (fun D h j=>L _ _ (vL D h j))
  exact ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,out.elim
    (fun h=>Or.inl ⟨fun t=>θ (σ t),fun t=>pθ _,fun t=>mθ _,h⟩) Or.inr⟩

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
