import AWGNPhysicalWeightedDeficitAxisRate
import AWGNFourInteriorUnionFrame
import AWGNCompactRankOneFamilyRoutes
import AWGNSpanningMacroAllCrossScoresFour

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 6900000 in
/-- After a merge annihilates three fixed probes in a four-dimensional normal
space, an unused antipodal pair forces its remaining compact coordinate to
vanish. The compactness uses the owner subframe so that all raw-to-projected
errors stay relative, even when the unused pair has unbounded raw profiles. -/
theorem third_antipodal_closes_probed_merge {m n r d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 4→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (p : Fin r→Fin n) (ρ : Fin r→Fin 4) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin 4→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin 3→Fin d→R) (B : Fin 2→CentroidBlock m)
    (bg : ∀ i,good (B i)) (bd : ∀ i j,B i≠A j)
    (v : CentroidBlock m→Fin d→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0)
    (l : Fin 2→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→dot (v (B 0)) x=0→x=(fun _=>0)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ (∀ j,RealConverges (fun t=>P (σ t) j) 0) ∧
      ∃ a b : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧
        RealConverges (fun t=>b t/s (σ t)) S ∧
        (∀ t D,good D→(∀ i,D≠A i)→dot (U (σ t)) (Z (σ t) D)≤K ∧
          realAbs (dot (U (σ t)) (Z (σ t) D)-dot (P (σ t)) (Z (σ t) D))≤
            a t*(K-dot (U (σ t)) (Z (σ t) D))) ∧
        ∀ t i,(∀ j,o i≠A j)→realAbs (dot (W (σ t) i) (P (σ t)))≤b t*(K-dot (U (σ t)) (Z (σ t) (o i))) := by
  classical
  intro U P hw inv exactProbe invL vL
  obtain ⟨a,b,a0,b0,aL,axisL,bN,J,tails⟩ := physical_weighted_deficit_projection_with_axis_rate W Z o A good ag ai
    s K H Q S G sp frame p ρ pi po hp γ γp γm rate
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let PJ := fun t=>P (τ t)
  obtain ⟨σ,ss,Ω,vec,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale (fun t (_ : Fin 1)=>PJ t)
  let ψ := fun t=>τ (σ t)
  have ps : StrictSteps ψ := strict_steps_compose_sequences τ σ ts ss
  let L := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h ψ ps
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P (ψ t)) 0
  let x := vec 0
  let Wgt := Ω 0
  have qp t : 0<q t := compact_weight_positive _ _
  let own := fun i=>∃ j,o i=A j
  have og := frame.2.2.2.2.2.2.1
  have tail t : J≤ψ t := by dsimp [ψ,τ];omega
  have ext i (h : ¬own i) : ∀ j,o i≠A j := fun j e=>h ⟨j,e⟩
  have own0 t i (h : own i) : dot (W (ψ t) i) (P (ψ t))=0 := by
    obtain ⟨j,hj⟩ := co i h
    rw [←hj]
    exact orthogonal_residual_spec _ _ _ _
  have rateb D (dg : good D) : RealConverges (fun t=>b t/inv t D) 0 := by
    have eq t : b t/inv t D=b t*centroidRawProfile (Z t D) := by
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t D) 0
      change inv t D*centroidRawProfile (Z t D)=1 at H
      have p : 0<inv t D := compact_weight_positive _ _
      have C := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show inv t D≠0 by grind only)
      have F := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show inv t D≠0 by grind only)
      grind only
    simpa only [eq] using bN D dg
  have N := own_rows_compact_profile_normal (fun t=>U (ψ t)) (fun t=>P (ψ t))
    (fun t=>W (ψ t)) (fun t i=>Z (ψ t) (o i)) (fun t i=>inv (ψ t) (o i)) q
    (fun t=>a (ψ t)) (fun t=>b (ψ t)) K Wgt x W0 (fun i=>v (o i)) (fun i=>ω (o i)) own
    (wl 0) (fun t=>le_of_lt (qp t)) (L _ _ aL) (fun t=>b0 _) (vl 0)
    (fun i j=>L _ _ (WL i j)) own0 (fun _ _ _=>compact_weight_positive _ _)
    (fun i _=>L _ _ (invL _ (og i))) (fun i _=>L _ _ (rateb _ (og i)))
    (fun i _ j=>L _ _ (vL _ (og i) j)) (fun t i h=>((tails _ (tail t)).1 _ (og i) (ext i h)).1)
    (fun t i h=>((tails _ (tail t)).1 _ (og i) (ext i h)).2)
    (fun t i h=>(tails _ (tail t)).2 i (ext i h))
  let FR := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps frame
  have XF := (physical_union_normalized_limits (fun t=>W (ψ t)) W0 (fun i j=>L _ _ (WL i j))
    (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K H Q S G FR p (fun i=>i) (fun i j h=>h)
    (fun i=>⟨p i,rfl⟩) (fun t=>hp (ψ t)) (fun t=>hw (ψ t)) (fun t=>U (ψ t)) q x N (vl 0)).1
  have xE i : dot (E i) x=0 := by
    have H := limit_dot _ _ _ _ (fun j=>limit_const (E i j)) XF
    have eq : (fun t=>dot (fun j=>E i j) (fun j=>q t*orthogonalResidual (W (ψ t)) (hw (ψ t)) (U (ψ t)) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,exactProbe,AwgnFieldToolkit.mul_zero]
    rw [eq] at H
    exact limit_unique _ _ _ H (limit_const 0)
  have pol i : dot (v (B i)) x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores (fun t=>U (ψ t)) (fun t=>P (ψ t)) (fun t=>Z (ψ t) (B i))
      q (fun t=>inv (ψ t) (B i)) (fun t=>a (ψ t)) K Wgt 0 x (v (B i))
      (wl 0) (by simpa only [bz] using L _ _ (invL _ (bg i))) (by grind only)
      (fun t=>le_of_lt (qp t)) (fun _=>le_of_lt (compact_weight_positive _ _)) (L _ _ aL)
      (vl 0) (fun j=>L _ _ (vL _ (bg i) j)) (fun t=>((tails _ (tail t)).1 _ (bg i) (bd i)).1)
      (fun t=>((tails _ (tail t)).1 _ (bg i) (bd i)).2)
  have xz := span x N xE (positive_dependency_polar_is_orthogonal (fun i=>v (B i)) l lp lz x pol 0)
  have L1 : Wgt=1 := by
    have M := mass 0
    change Wgt+coordSize x=1 at M
    rw [xz] at M
    have Z : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at M
  refine ⟨ψ,ps,fun j=>?_,(fun t=>a (ψ t)),(fun t=>b (ψ t)),(fun t=>a0 _),(fun t=>b0 _),L _ _ aL,L _ _ axisL,?_,?_⟩
  · have Lq : RealConverges q 1 := by simpa only [←L1] using wl 0
    have Lp : RealConverges (fun t=>q t*P (ψ t) j) 0 := by
      simpa only [show vec 0 j=0 from congrFun xz j] using vl 0 j
    have H := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Lq Lp
    simpa only [show (0:R)/1=0 by grind only] using H
  · exact fun t D dg dA=>(tails _ (tail t)).1 D dg dA
  · exact fun t i no=>(tails _ (tail t)).2 i no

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
