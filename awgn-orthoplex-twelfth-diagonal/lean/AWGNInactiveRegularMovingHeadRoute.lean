import AWGNInactiveRegularSecondCompactRoute
import AWGNBoundaryBoundedRegularFinish
import AWGNEighthRegularSpanningSelector
import AWGNNestedCompactGaugeGap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9500000 in
theorem physical_inactive_regular_moving_head_compact_route {m n h a b k d : Nat}
    (dim : d=h+b)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Head : Fin h→Fin d→R) (HI : CoordinateIndependent Head)
    (HT : Nat→Fin h→Fin d→R) (HL : ∀ i j,RealConverges (fun t=>HT t i j) (Head i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ab : ∀ i j,A i≠B j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (s eps w : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (wp : ∀ t,0<w t)
    (θ : Nat→Fin a→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (v : Fin b→Fin d→R) (VI : CoordinateIndependent v)
    (vn : ∀ i j,dot (Head i) (v j)=0) (vv : ∀ i j,i≠j→dot (v i) (v j)≤0)
    (f : Fin (k+1)→Fin d→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (Head i) (f j)=0)
    (C : R) (C0 : 0≤C) (covers : ∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→centroidRawProfile (Z t (o i))≤C) :
    let hw := fr.2.2.2.2.2.2.2.1
    let oa := fun i=>virtualOwnerTag A (o i)
    let ob := fun i=>virtualOwnerTag B (o i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    let U := fun t=>coordinates (fun j=>Z t (A j)) (θ t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ t i,dot (HT t i) (P t)=0) →
    (∀ j,RealConverges (fun t=>w t*P t j) 0) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (v i j)) →
    (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (U (σ t)) (fun i=>Z (σ t) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin d→R,∃ c : Fin b→R,
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ (∀ i,0≤c i) ∧ 0<dot y y ∧
        y=(fun j=> -(coordinates v c j)) ∧
        (∀ i j,c i=0→0<c j→dot (v i) (v j)=0) ∧
        (∀ i,0<c i→∀ j,dot (v i) (f j)=0) ∧
        (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>w (σ t)/q t) 0 ∧
        ∀ i,RealConverges (fun t=>q t*z (σ t) i*(K-dot (U (σ t)) (Z (σ t) (B i)))) (-(dot y (v i)))) := by
  subst d
  intro hw oa ob z U P x Pn wP zL vL vy ox fx
  obtain ⟨σ,ss,ω,vv',bounds,qL,yL,mass,_,_⟩ := simultaneous_compact_mixed_scale (fun t (_ : Fin 1)=>P t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  let y := vv' 0
  have qP t : 0<q t := compact_weight_positive _ _
  let L := fun (X : Nat→R) (b : R) (h : RealConverges X b)=>limit_along_strict_steps X b h σ ss
  have Yn i : dot (Head i) y=0 := by
    have H := limit_dot _ _ _ _ (fun j=>L _ _ (HL i j)) (yL 0)
    have E : (fun t=>dot (HT (σ t) i) (fun j=>q t*P (σ t) j))=(fun _=>0) := by
      funext t;rw [dot_scale_right_real,Pn,AwgnFieldToolkit.mul_zero]
    change RealConverges (fun t=>dot (HT (σ t) i) (fun j=>q t*P (σ t) j)) _ at H
    rw [E] at H
    exact limit_unique _ _ _ H (limit_const 0)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vf i j : dot (v i) (f j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B i)) (fun t=>Z t (F j)) (fun t=>z t i)
      (v i) (f j) K (fun _=>le_of_lt (compact_weight_positive _ _)) (zL i) (vL i) (fl j)
      (fun t=>cap t _ _ (bg i) (fg j) (Ne.symm (fb j i)))
  have frame := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr
  obtain ⟨g,pol,err⟩ := physical_regular_boundary_uniform_from_owner_labels
    (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (σ t)) o good A B ag bg ab
    (fun t=>s (σ t)) (fun t=>eps (σ t)) q K H Q S G frame (fun t=>sp _) (L _ _ sL)
    (fun t=>ep _) (L _ _ eL) F fg fa f (fun i j=>L _ _ (fl i j)) (fun t=>θ (σ t)) (fun t=>θ0 _) (fun t=>θ1 _)
    (fun i=>L _ _ (zL i)) y v (ω 0) (fun t=>le_of_lt (qP t)) (qL 0) C C0 (fun t=>covers _)
    (yL 0) (fun i j=>L _ _ (vy i j)) (fun t=>ox _) (fun t=>fx _)
  refine ⟨σ,ss,?_⟩
  by_cases pp : 0<ω 0
  · left
    exact bounded_regular_boundary_after_scaled_transfer (fun t=>W (σ t)) (fun t=>hw (σ t)) Head HI v VI vn vv
      (fun t=>U (σ t)) (fun t i=>Z (σ t) (F i)) q K (ω 0) y f
      (fun t=>le_of_lt (qP t)) (qL 0) pp
      (fun t i=>centroid_dot_cap _ _ _ K (θ1 (σ t)) (θ0 (σ t)) (fun j=>cap _ _ _ (ag j) (fg i) (Ne.symm (fa i j))))
      (yL 0) (fun i j=>L _ _ (fl i j)) Yn fn (fun i=>by rw [dot_comm];exact pol i) vf err
  · right
    have ωz : ω 0=0 := by have H:=(bounds 0).1;grind only
    have yP : 0<dot y y := by
      apply centroid_heavy_self_positive
      have H := mass 0
      rwa [ωz,AwgnFieldToolkit.zero_add] at H
    have q0 : RealConverges q 0 := by simpa only [ωz] using qL 0
    obtain ⟨c,c0,anti,sep⟩ := ambient_full_polar_negative_cone Head HI v VI vn vv y Yn (fun i=>by rw [dot_comm];exact pol i)
    have yf i : dot y (f i)≤0 := by
      obtain ⟨e,h,e0,h0,el,hl,b⟩ := err i
      have H := (scaled_boundary_finite_receiver_limit (fun t=>W (σ t)) (fun t=>hw (σ t))
        (fun t=>U (σ t)) (fun t=>Z (σ t) (F i)) q e h K 0 y (f i)
        (fun t=>le_of_lt (qP t)) q0 e0 h0 el hl
        (fun t=>centroid_dot_cap _ _ _ K (θ1 (σ t)) (θ0 (σ t))
          (fun j=>cap _ _ _ (ag j) (fg i) (Ne.symm (fa i j))))
        (yL 0) (fun j=>L _ _ (fl i j)) b).2.1
      rwa [AwgnFieldToolkit.zero_mul] at H
    have recv i (cp : 0<c i) j : dot (v i) (f j)=0 := by
      let T := fun u=> -(c u*dot (v u) (f j))
      have T0 u : 0≤T u := by
        have H := mul_nonneg (c0 u) (show 0≤ -(dot (v u) (f j)) by have L:=vf u j;grind only)
        dsimp [T];grind only
      have E : finSum T=dot y (f j) := by
        rw [anti,show (fun j=> -(coordinates v c j))=(fun j=>(-1:R)*coordinates v c j) by funext j;grind only,
          dot_scale_left_real,dot_comm (coordinates v c),AwgnFieldProjection.dot_coordinates]
        have Q : T=(fun u=>(-1:R)*(c u*dot (f j) (v u))) := by
          funext u;dsimp [T];rw [dot_comm (f j)];grind only
        rw [Q,AwgnFieldProjection.finSum_scale]
      have H := nonnegative_finSum_term_le T T0 i
      rw [E] at H
      by_cases e : dot (v i) (f j)=0
      · exact e
      · have Q := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v i) (f j)) by have h:=vf i j;grind only)
        have G:=yf j
        dsimp [T] at H
        grind only
    refine ⟨q,y,c,qP,q0,c0,yP,anti,sep,recv,yL 0,?_,g⟩
    exact nested_compact_gauge_gap (fun t=>w (σ t)) q (fun t=>P (σ t)) y
      (fun t=>le_of_lt (wp _)) qP (fun j=>L _ _ (wP j)) (yL 0) yP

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
