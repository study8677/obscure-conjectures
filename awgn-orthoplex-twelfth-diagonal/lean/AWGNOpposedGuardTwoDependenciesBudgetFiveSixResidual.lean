import AWGNPhysicalWeightedDeficitFullRowBudget
import AWGNSimplexCoveringCompact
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
theorem two_dependencies_and_divergent_guard_closes_merge_with_budget_fiveSixResidual {m n r a e b k : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (p : Fin r→Fin n) (ρ : Fin r→Fin a) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+6)→R) (B : Fin (b+1)→CentroidBlock m)
    (bg : ∀ i,good (B i)) (bd : ∀ i a,B i≠A a)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ j,0<l j)
    (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (pc : SimplexCompactCovering W W0 Z o good B s K S v id)
    (Gd : CentroidBlock m) (gg : good Gd) (gd : ∀ i,Gd≠A i) (gz : ω Gd=0)
    (gw : pc.weight=0) (c : R) (cp : 0<c)
    (gv : ∀ j,pc.val j= -(c*v Gd j))
    (C : Fin k→Fin 2→CentroidBlock m) (cg : ∀ i j,good (C i j)) (cd : ∀ i j q,C i j≠A q)
    (cz : ∀ i j,ω (C i j)=0) (lC : Fin k→Fin 2→R) (lpC : ∀ i j,0<lC i j)
    (lzC : ∀ i,coordinates (fun j=>v (C i j)) (lC i)=(fun _=>0))
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       (∀ j,dot (v (B j)) x=0)→(∀ i j,dot (v (C i j)) x=0)→dot (v Gd) x=0→x=(fun _=>0)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ (∀ j,RealConverges (fun t=>P (σ t) j) 0) ∧
      ∃ a b M : Nat→R,(∀ t,0≤M t) ∧ RealConverges M 0 ∧ (∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧
        RealConverges (fun t=>b t/s (σ t)) S ∧
        (∀ t D,good D→(∀ i,D≠A i)→dot (U (σ t)) (Z (σ t) D)≤K ∧
          realAbs (dot (U (σ t)) (Z (σ t) D)-dot (P (σ t)) (Z (σ t) D))≤
            a t*(K-dot (U (σ t)) (Z (σ t) D))) ∧
        (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W (σ t) i) (P (σ t)))≤b t*(K-dot (U (σ t)) (Z (σ t) (o i)))) ∧
        (∀ t i,s (σ t)*realAbs (projectionCoefficients (fun k=>W (σ t) (p k)) (hp (σ t)) (U (σ t)) i)
          ≤M t*γ (σ t) (ρ i)) := by
  classical
  intro U P hw inv exactProbe invL vL
  obtain ⟨a,b,M,M0,ML,a0,b0,aL,axisL,bN,J,tails⟩ := physical_weighted_deficit_projection_with_axis_and_coefficient_rate W Z o A good ag ai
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
    (fun t i h=>(tails _ (tail t)).2.1 i (ext i h))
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
  have pol (D : CentroidBlock m) (dg : good D) (dA : ∀ j,D≠A j) (dz : ω D=0) : dot (v D) x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores (fun t=>U (ψ t)) (fun t=>P (ψ t)) (fun t=>Z (ψ t) D)
      q (fun t=>inv (ψ t) D) (fun t=>a (ψ t)) K Wgt 0 x (v D)
      (wl 0) (by simpa only [dz] using L _ _ (invL _ dg)) (by grind only)
      (fun t=>le_of_lt (qp t)) (fun _=>le_of_lt (compact_weight_positive _ _)) (L _ _ aL)
      (vl 0) (fun j=>L _ _ (vL _ dg j)) (fun t=>((tails _ (tail t)).1 _ dg dA).1)
      (fun t=>((tails _ (tail t)).1 _ dg dA).2)
  let V := fun t=>coordinates (fun i=>Z t (B i)) (pc.α t)
  let Qr := fun t=>orthogonalResidual (fun i=>W t (pc.p i)) (pc.h t) (V t)
  let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr (ψ t)) 0
  have bLim : RealConverges (fun t=>b (ψ t)/s (ψ t)) S := L _ _ axisL
  have be t : s (ψ t)*(b (ψ t)/s (ψ t))=b (ψ t) := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=b (ψ t)) (show s (ψ t)≠0 by have X:=sp (ψ t);grind only)
    grind only
  have rel : RelativeScoreTail (fun t=>dot (U (ψ t)) (V (ψ t))) (fun t=>dot (P (ψ t)) (Qr (ψ t))) K := by
    let Y := fun t i=>Z (ψ t) (B i)
    let T := fun t i=>W (ψ t) (pc.p i)
    let coeff := fun t=>projectionCoefficients (T t) (pc.h (ψ t)) (V (ψ t))
    apply two_owner_external_cross_tail (fun t=>U (ψ t)) (fun t=>P (ψ t)) Y (fun t=>pc.α (ψ t))
      (fun t i=>le_of_lt (pc.ap _ i)) (fun t=>pc.am _) T coeff pc.loc K S
      (fun t=>a (ψ t)) (fun t=>s (ψ t)) (fun t=>b (ψ t)/s (ψ t)) (fun t=>pc.coef (ψ t))
      (fun t=>a0 _) (fun t=>le_of_lt (sp _)) (fun t=>frame_div_nonnegative _ _ (b0 _) (sp _))
      (fun t=>pc.coef0 _) (L _ _ aL) bLim (L _ _ pc.coefL)
      (fun t i=>((tails _ (tail t)).1 _ (bg i) (bd i)).1) (fun t i=>((tails _ (tail t)).1 _ (bg i) (bd i)).2) ?_
      (fun t i=>pc.budget (ψ t) i)
    intro t i
    rw [be,dot_comm (P (ψ t))]
    have K := (tails _ (tail t)).2.1 (pc.p i) (fun j=>by rw [pc.po];exact bd _ j)
    rwa [pc.po] at K
  have pairNon : dot x pc.val≤0 := normalized_relative_pair_score_nonpositive
    (fun t=>dot (U (ψ t)) (V (ψ t))) (fun t=>P (ψ t)) (fun t=>Qr (ψ t)) q z K Wgt 0 x pc.val rel
    (fun t=>le_of_lt (qp t)) (fun _=>le_of_lt (compact_weight_positive _ _)) (wl 0)
    (by simpa only [id,gw] using L _ _ pc.weightL) (by rw [AwgnFieldToolkit.mul_zero])
    (vl 0) (fun j=>by simpa only [id] using L _ _ (pc.valL j))
  have zeroG : dot (v Gd) x=0 := by
    have m := pol Gd gg gd gz
    have eq : pc.val=(fun j=>(-c)*v Gd j) := funext (fun j=>by rw [gv];grind only)
    rw [eq,dot_scale_right_real,dot_comm x] at pairNon
    by_cases H : dot (v Gd) x=0
    · exact H
    · have K := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v Gd) x) by grind only)
      grind only
  have xz := span x N xE (positive_dependency_polar_is_orthogonal (fun i=>v (B i)) l lp lz x
    (fun i=>pol (B i) (bg i) (bd i) (bz i)))
    (fun i j=>positive_dependency_polar_is_orthogonal (fun j=>v (C i j)) (lC i) (lpC i) (lzC i) x
      (fun j=>pol (C i j) (cg i j) (cd i j) (cz i j)) j) zeroG
  have L1 : Wgt=1 := by
    have M := mass 0
    change Wgt+coordSize x=1 at M
    rw [xz] at M
    have Z : coordSize (fun _ : Fin (n+6)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at M
  refine ⟨ψ,ps,fun j=>?_,(fun t=>a (ψ t)),(fun t=>b (ψ t)),(fun t=>M (ψ t)),(fun t=>M0 _),L _ _ ML,(fun t=>a0 _),(fun t=>b0 _),L _ _ aL,L _ _ axisL,?_,?_,?_⟩
  · have Lq : RealConverges q 1 := by simpa only [←L1] using wl 0
    have Lp : RealConverges (fun t=>q t*P (ψ t) j) 0 := by
      simpa only [show vec 0 j=0 from congrFun xz j] using vl 0 j
    have H := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Lq Lp
    simpa only [show (0:R)/1=0 by grind only] using H
  · exact fun t D dg dA=>(tails _ (tail t)).1 D dg dA
  · exact fun t i no=>(tails _ (tail t)).2.1 i no
  · exact fun t i=>(tails _ (tail t)).2.2 i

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
