import AWGNCompanionExternalGramSum
import AWGNScaledTwoOwnerCrossTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt)

theorem zero_additive_relative_score_tail
    (U P a : Nat→R) (K : R) (a0 : ∀ t,0≤a t) (aL : RealConverges a 0)
    (h : ∀ t,U t≤K ∧ realAbs (U t-P t)≤a t*(K-U t)) :
    RelativeScoreTail U P K := by
  refine ⟨fun t=>(h t).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,aL,limit_const 0,fun t=>?_⟩
  simpa only [AwgnFieldToolkit.add_zero] using (h t).2

set_option maxHeartbeats 5200000 in
theorem physical_companion_score_glue {m n d k r : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (W0 : Fin n→Fin d→R) (w0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (sp : ∀ t,0<s t)
    (M P E : Nat→Fin d→R) (amp : Nat→R) (x y : Fin d→R)
    (EL : ∀ j,RealConverges (fun t=>E t j) (x j)) (xy : 0<dot x y)
    (ray : ∀ t j,orthogonalResidual (W t) (frame.2.2.2.2.2.2.2.1 t) (P t) j=amp t*E t j)
    (EN : ∀ t j,dot (E t) (W t j)=0)
    (B : Fin 2→CentroidBlock m) (bg : ∀ j,good (B j))
    (p : Fin r→Fin n) (po : Fin r→Fin 2) (owner : ∀ j,o (p j)=B (po j))
    (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (β : Nat→Fin 2→R) (bp : ∀ t j,0<β t j) (b1 : ∀ t,finSum (β t)=1)
    (u h LB : Nat→R) (u0 : ∀ t,0≤u t) (uL : RealConverges u 0)
    (h0 : ∀ t,0≤h t) (hL : RealConverges h 0) (density : ∀ t,u t≤h t*β t 0)
    (LB0 : ∀ t,0≤LB t) (budget : RealConverges (fun t=>s t*s t*LB t) 0)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i))
    (f : Fin k→Fin d→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (C : Fin k→R) (C0 : ∀ i,0≤C i)
    (isB : Fin n→Bool) (ob : Fin n→Fin 2)
    (mask : ∀ i,isB i=true→o i=B (ob i))
    (covered : ∀ i,isB i=true→∃ j,p j=i)
    (a ax bcoeff bscore : Nat→R) (axLim : R)
    (a0 : ∀ t,0≤a t) (aL : RealConverges a 0) (ax0 : ∀ t,0≤ax t) (axL : RealConverges ax axLim)
    (bc0 : ∀ t,0≤bcoeff t) (bcL : RealConverges bcoeff 0)
    (bs0 : ∀ t,0≤bscore t) (bsL : RealConverges bscore 0) :
    let hw := frame.2.2.2.2.2.2.2.1
    let N := fun t D=>centroidRawProfile (Z t D)
    let Y := fun t j=>Z t (B j)
    let Fv := fun t i=>Z t (F i)
    let V := fun t=>coordinates (Y t) (β t)
    let PreB := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (V t)
    let Fp := fun t j=>u t*Y t 0 j
    (∀ t,u t*N t (B 0)≤1) →
    (∀ t i,N t (F i)≤C i) →
    (∀ t j,N t (B j)≤LB t*β t j) →
    (∀ j,RealConverges (fun t=>Fp t j) (y j)) →
    (∀ j,RealConverges (fun t=>PreB t j) 0) →
    (∀ t,dot (E t) (V t)=0) →
    (∀ t j,dot (M t) (Y t j)≤K ∧ realAbs (dot (M t) (Y t j)-dot (P t) (Y t j))≤a t*(K-dot (M t) (Y t j))) →
    (∀ t i,dot (M t) (Fv t i)≤K ∧ realAbs (dot (M t) (Fv t i)-dot (P t) (Fv t i))≤a t*(K-dot (M t) (Fv t i))) →
    (∀ t i j,o i=B j→realAbs (dot (W t i) (P t))≤s t*ax t*(K-dot (M t) (Y t j))) →
    (∀ t j,s t*realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t) (V t) j)≤bcoeff t*β t (po j)) →
    (∀ t i,dot (V t) (Fv t i)≤K ∧ realAbs (dot (V t) (Fv t i)-dot (PreB t) (Fv t i))≤bscore t*(K-dot (V t) (Fv t i))) →
    (∀ i,isB i=false→RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (PreB t) i) 0) →
    (∀ i,isB i=false→RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (Fp t) i) 0) →
    (∀ i,isB i=false→∀ j,RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (Fv t j) i) 0) →
    RealConverges (fun t=>dot (M t) (V t)) 0 ∧
      (∀ i,RealConverges (fun t=>dot (M t) (Fv t i)) 0) ∧
      (∀ i,RealConverges (fun t=>dot (V t) (Fv t i)) 0) := by
  intro hw N Y Fv V PreB Fp FpN FN BN fpL qL EZ mb mf sharp bc bf outV outU outF
  have fr : PhysicalMixedFrameTail Z W o good s K H Q S G := frame
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  let v := fun t=>dot (M t) (V t)
  let U0 := fun t=>dot (M t) (Y t 0)
  let Uf := fun i t=>dot (M t) (Fv t i)
  have b0 t i := le_of_lt (bp t i)
  have gb t i : 0≤N t (o i) := centroid_raw_profile_nonneg _
  have D t i (h : isB i=true) : N t (o i)≤LB t*β t (ob i) := by rw [mask i h];exact BN _ _
  have axB t i (h : isB i=true) : realAbs (dot (P t) (W t i))≤ax t*s t*(K-dot (M t) (Y t (ob i))) := by
    have H := sharp t i (ob i) (mask i h)
    rw [dot_comm (W t i)] at H
    exact AwgnFieldToolkit.le_trans H (by grind only)
  have VC : RelativeScoreTail v (fun t=>dot (P t) (PreB t)) K :=
    scaled_two_owner_external_cross_tail M P Y β b0 b1 (fun t j=>W t (p j))
      (fun t=>projectionCoefficients (fun j=>W t (p j)) (hp t) (V t)) po K axLim a s ax bcoeff
      a0 sp ax0 bc0 aL axL bcL (fun t i=>(mb t i).1) (fun t i=>(mb t i).2)
      (fun t i=>by rw [dot_comm];exact sharp t _ _ (owner i)) bc
  have UC : RelativeScoreTail U0 (fun t=>dot (P t) (Y t 0)) K :=
    zero_additive_relative_score_tail _ _ a K a0 aL (fun t=>mb t 0)
  have FC i : RelativeScoreTail (Uf i) (fun t=>dot (P t) (Fv t i)) K :=
    zero_additive_relative_score_tail _ _ a K a0 aL (fun t=>mf t i)
  have orth t : dot (E t) (orthogonalResidual (W t) (hw t) (PreB t))=0 := by
    have H := reference_dot_own_projection (fun j=>W t (p j)) (hp t) (E t) (V t) (fun j=>EN t (p j))
    have rr := reference_dot_own_projection (W t) (hw t) (E t) (PreB t) (EN t)
    rw [←rr,←H]
    exact EZ t
  have marginal t : β t 0*(K-U0 t)≤K-v t := by
    have H := convex_deficit_identity_receiver (Y t) (M t) (β t) K (b1 t)
    have E : (fun i=>β t i*(K-dot (Y t i) (M t)))=(fun i=>β t i*(K-dot (M t) (Y t i))) := by
      funext i;rw [dot_comm (Y t i)]
    rw [E,dot_comm (V t)] at H
    rw [←H]
    have g0 (i : Fin 2) : 0≤K-dot (M t) (Y t i) := by have H:=(mb t i).1;grind only
    exact finite_sum_entry_le (fun i=>β t i*(K-dot (M t) (Y t i)))
      (fun i=>mul_nonneg (b0 t i) (g0 i)) (0:Fin 2)
  let Cb := fun t=>H*finSum (fun j=>(s t*N t (o j))*realAbs (projectionCoefficients (W t) (hw t) (PreB t) j))
  have coeffL := vanishing_input_projection_coefficients W W0 hw w0 WL PreB qL
  obtain ⟨non,L⟩ := vanishing_projection_coefficient_charge W PreB hw s
    (fun t i=>N t (o i)) s0 gb (fun i=>shr _ (og i)) coeffL
  have cb0 t : 0≤Cb t := mul_nonneg H0 (non t)
  have cbL : RealConverges Cb 0 := dual_scale_const_limit _ H L
  have qb t i (h : isB i=true) :
      realAbs (projectionCoefficients (W t) (hw t) (PreB t) i)≤Cb t*s t*N t (o i) := by
    obtain ⟨j,jp⟩ := covered i h
    have zero : dot (W t i) (PreB t)=0 := by rw [←jp];exact orthogonal_residual_spec _ _ _ j
    have T := zero_rhs_projection_weighted_charge (W t) (hw t) (PreB t) (fun j=>N t (o j)) H (s t) i
      (gb t) H0 (s0 t) (gc t i) zero
    apply AwgnFieldToolkit.le_trans T
    dsimp [Cb]
    grind only
  have VR := companion_external_gram_sum W hw M P PreB Y β isB ob s LB ax Cb (fun t i=>N t (o i)) K axLim 0
    s0 LB0 ax0 cb0 axL cbL budget bp b1 (fun t i=>(mb t i).1)
    (fun t i h=>⟨gb t i,D t i h,axB t i h,qb t i h⟩) outV
  have UR := companion_external_gram_sum W hw M P Fp Y β isB ob s LB ax (fun _=>2*Q)
    (fun t i=>N t (o i)) K axLim (2*Q) s0 LB0 ax0
    (fun _=>mul_nonneg (show (0:R)≤2 by grind only) Q0) axL (limit_const _) budget bp b1 (fun t i=>(mb t i).1)
    (fun t i h=>⟨gb t i,D t i h,axB t i h,by
      have T := normalized_external_receiver_row_budget W Z o good s K H Q S G fr (B 0) (bg 0) u 1 u0 (by grind only) FpN t i
      exact AwgnFieldToolkit.le_trans T (by grind only)⟩) outU
  have FR i := companion_external_gram_sum W hw M P (fun t=>Fv t i) Y β isB ob s LB ax
    (fun _=>2*Q*C i) (fun t i=>N t (o i)) K axLim (2*Q*C i)
    s0 LB0 ax0 (fun _=>mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) (C0 i))
    axL (limit_const _) budget bp b1 (fun t i=>(mb t i).1)
    (fun t j h=>⟨gb t j,D t j h,axB t j h,by
      have T := normalized_external_receiver_row_budget W Z o good s K H Q S G fr (F i) (fg i) (fun _=>1) (C i)
        (fun _=>by grind only) (C0 i) (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using FN t i) t j
      simp only [Lean.Grind.Semiring.one_mul] at T
      exact AwgnFieldToolkit.le_trans T (by grind only)⟩) (fun j h=>outF j h i)
  obtain ⟨av,bv,av0,bv0,avL,bvL,Vr⟩ := VR
  obtain ⟨au,bu,_,_,auL,buL,Ur⟩ := UR
  obtain ⟨vL,_,_,fUL⟩ := companion_frame_score_assembly W hw P PreB E (fun t=>Y t 0) Fv x y f amp u (fun t=>β t 0) h
    v U0 Uf K ray EL fpL fL xy orth VC UC FC u0 uL (fun t=>b0 _ _) h0 hL marginal density
    ⟨av,bv,av0,bv0,avL,bvL,Vr⟩ ⟨au,bu,auL,buL,Ur⟩ FR
  refine ⟨vL,fUL,fun i=>?_⟩
  have L := limit_dot _ _ _ _ qL (fL i)
  rw [dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right] at L
  exact relative_score_tail_limit (zero_additive_relative_score_tail _ _ bscore K bs0 bsL (fun t=>bf t i)) L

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
