import AWGNEighthTriangleSingletonPlaneDispatch
import AWGNTriangleSingletonFixedProbes
import AWGNPhysicalTriangleOwnerCompactPacket
import AWGNTriangleSingletonCommonLine
import AWGNPhysicalTriangleFullNormalizer
import AWGNRotatedTriangleSingletonSolve
import AWGNDualOwnRowsAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4500000 in
/-- The three-ray and singleton physical branch either yields a bounded
macro with finite receiver scores or an exact positive four-source
balance with all of the synchronized original physical rates. -/
theorem eighth_physical_triangle_singleton_routes {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 3→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B) (fg : ∀ i,good (F i))
    (ab : ∀ i,B≠A i) (af : ∀ i j,F i≠A j) (bf : ∀ i,F i≠B)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>v (A i.succ)))
    (be : ∀ i,dot (v (A i)) (v B)=0)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0) (fp : ∀ i,0<ω (F i))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (f : Fin k→Fin (n+4)→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let hW := frame.2.2.2.2.2.2.2.1
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ α : Nat→Fin 3→R,(∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      (HasTargetDotEdges k (fun t=>Fin.cases (U t) (fun i=>Z (τ t) (F i))) ∨
       HasTargetDotEdges k (fun t i=>Z (τ t) (F i)) ∨
       ((∀ i j,dot (W0 j) (f i)=0) ∧ (∀ i j,dot (v (A j)) (f i)=0) ∧ (∀ i,dot (v B) (f i)=0) ∧
        (∀ j,dot (W0 j) (v B)=0) ∧ (∀ i j,dot (W0 j) (v (A i))=0) ∧
                ∃ w : Nat→R, (∀ t,0<w t) ∧ RealConverges w 0 ∧
        ∃ LA : Nat→R, (∀ t,0≤LA t) ∧ (∀ t i,N (τ t) (A i)≤LA t*α t i) ∧
        RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*N (τ t) (A i))) 0 ∧
        RealConverges (fun t=>1/(w t*finSum (fun i=>α t i*N (τ t) (A i)))) 0 ∧
        (∀ i,RealConverges (fun t=>s (τ t)/(w t*α t i)) 0) ∧
        (∀ t,dot (U t) (Z (τ t) B)≤K) ∧
        ∃ c g : R,0<c ∧ 0<g ∧
        RealConverges (fun t=>w t*inv (τ t) B*(K-dot (U t) (Z (τ t) B))) g ∧
        ∃ J : Nat,∃ θ : Nat→Fin 3→R,∃ lam mu : Nat→R,
        (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
        RealConverges (fun t=>w (t+J)*(mu t/lam t)/inv (τ (t+J)) B) c ∧
        (∀ t,finSum (θ t)=lam t) ∧
        (∀ t i,0<θ t i ∧ lam t*α (t+J) i≤2*θ t i ∧ θ t i≤2*lam t*α (t+J) i) ∧
        let E : Fin 3→Fin (n+4)→R := Fin.cases (v B) (fun i=>v (A i.succ))
        ∀ t j,dot (E j) (orthogonalResidual (W (τ (t+J))) (hW (τ (t+J)))
          (fun j=>coordinates (fun i=>Z (τ (t+J)) (A i)) (θ t) j+mu t*Z (τ (t+J)) B j))=0)) := by
  intro N inv hW wl vL
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hi,_,ow,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  obtain ⟨τ,ts,r,p,h,α,lam,LA,ap,am,la0,lai,laL,lamP,lamL,dp,de,yp,a,a0,al,err,L,vM,L0,wL,mL,vMass,vn,ve⟩ :=
    physical_triangle_owner_compact_packet W W0 hi WL o A Z good og ag s K H Q S G s0 H0 Q0 S0 G0
      ω v (fun i=>v (A i)) l lp lm lz aff (fun i=>vL _ (ag i)) wl vL shr coarse xc sm sharp xy cap
  have TL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H τ ts
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W' t (p i)) (h (τ t)) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let z := fun t=>inv (τ t) B
  let den := fun t=>finSum (fun i=>lam t i*inv (τ t) (A i))
  have wp t : 0<w t := compact_weight_positive _ _
  have zp t : 0<z t := compact_weight_positive _ _
  have zL : RealConverges z 0 := by have M:=TL _ _ (wl B bg);rwa [bz] at M
  have zB j : RealConverges (fun t=>z t*Z' t B j) (v B j) := TL _ _ (vL B bg j)
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := by
    have mm : RealConverges (fun t=>inv t D*N t D) 1 := by
      have E : (fun t=>inv t D*N t D)=(fun _=>1) := funext (fun t=>compact_weight_profile_mass _ _)
      rw [E]
      exact limit_const 1
    have rearr (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
    exact normalized_physical_owner_orthogonality W W0 WL (fun t j=>N t (o j)) s Q (fun j=>shr _ (og j))
      (fun t=>Z t D) (fun t=>inv t D) (fun t=>N t D) (v D) 1
      (fun t=>le_of_lt (compact_weight_positive _ _)) mm (vL D dg)
      (fun t j=>by rw [←rearr Q (s t) (N t D) (N t (o j))];exact xc t D dg j) i
  have fV i : v (F i)=(fun j=>ω (F i)*f i j) := by
    funext j
    exact limit_unique _ _ _ (vL _ (fg i) j) (limit_mul _ _ _ _ (wl _ (fg i)) (fL i j))
  have fN i j : dot (W0 j) (f i)=0 := by
    have H := norm _ (fg i) j
    rw [fV i,dot_scale_right_real] at H
    have E := div_mul_cancel (a:=1) (show ω (F i)≠0 by have P:=fp i;grind only)
    have X := congrArg (fun t:R=>(1/ω (F i))*t) H
    grind only
  have fE i j : dot (v (A j)) (f i)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun j=>v (A j)) l lp lz (f i)
    intro j
    have w0 : RealConverges (fun t=>inv t (A j)) 0 := by have H:=wl _ (ag j);rwa [az j] at H
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A j)) (fun t=>Z t (F i))
      (fun t=>inv t (A j)) _ _ K (fun t=>le_of_lt (compact_weight_positive _ _)) w0
      (vL _ (ag j)) (fL i) (fun t=>cap t _ _ (ag j) (fg i) (Ne.symm (af i j)))
  have ppos D (dg : good D) (D0 : ω D=0) : 0<dot (v D) (v D) := by
    apply centroid_heavy_self_positive
    have H := mass D dg
    rwa [D0,AwgnFieldToolkit.zero_add] at H
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H
    (fun i=>shr _ (og i)) (fun t i j=>by have H:=coarse t i j;grind only)
  have UV : RelativeScoreTail (fun t=>dot (U t) (Z' t B)) (fun t=>dot (P t) (Z' t B)) K :=
    ⟨fun t=>(err t B bg ab).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,al,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t B bg ab).2⟩
  have UX i : RelativeScoreTail (fun t=>dot (U t) (Z' t (F i))) (fun t=>dot (P t) (Z' t (F i))) K :=
    ⟨fun t=>(err t _ (fg i) (af i)).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,al,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ (fg i) (af i)).2⟩
  let pre : Fin (n+2)→Fin (n+4)→R := AwgnFieldProjection.joinVectors W0 (fun i : Fin 2=>v (A i.succ))
  have prei : CoordinateIndependent pre := AwgnFieldProjection.independent_orthogonal_join W0
    (fun i : Fin 2=>v (A i.succ))
    (AwgnFieldProjection.orthogonal_independent W0 (fun i=>by rw [Wo];grind only) Woo)
    tind (fun i j=>norm _ (ag j.succ) i)
  have pn (x : Fin (n+4)→R) (hn : ∀ i,dot (W0 i) x=0)
      (hn' : ∀ i : Fin 2,dot (v (A i.succ)) x=0) j : dot (pre j) x=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simpa only [pre,AwgnFieldProjection.joinVectors,Fin.addCases_left] using hn i
    · simpa only [pre,AwgnFieldProjection.joinVectors,Fin.addCases_right] using hn' i
  have route := triangle_singleton_two_plane_dispatch pre prei U P (fun t=>Z' t B)
    (fun t i=>Z' t (F i)) w z L K vM (v B) f L0 (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t))
    wL zL mL zB (fun i j=>TL _ _ (fL i j)) (pn _ vn ve) (pn _ (norm B bg) (fun i=>be i.succ))
    (fun i=>pn _ (fN i) (fun j=>fE i j.succ)) vMass (ppos _ bg bz) UV UX
    (fun t i=>cap (τ t) _ _ bg (fg i) (Ne.symm (bf i)))
  refine ⟨τ,ts,α,ap,am,?_⟩
  rcases route with cl|cl|⟨LZ,⟨c,cp,op⟩,qF⟩
  · exact Or.inl cl
  · exact Or.inr (Or.inl cl)
  · right;right
    have wl0 : RealConverges w 0 := by rwa [←LZ]
    have vnz : ∃ j,vM j≠0 := by
      apply Classical.byContradiction
      intro N
      have E : vM=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>N ⟨j,h⟩))
      rw [E,LZ,AwgnFieldToolkit.zero_add] at vMass
      have M : coordSize (fun _ : Fin (n+4)=>(0:R))=0 := by
        simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
      rw [M] at vMass
      grind only
    have frame' : PhysicalMixedFrameTail Z' W' o good s' K H Q S G :=
      ⟨fun D dg=>TL _ _ (shr D dg),fun t=>s0 _,H0,Q0,S0,G0,og,fun t=>hi _,
        ⟨W0,fun i j=>TL _ _ (WL i j)⟩,fun t=>ow (τ t),fun t=>eq (τ t),
        fun t=>coarse (τ t),fun t=>xc (τ t),fun t=>sm (τ t),fun t=>sharp (τ t),
        fun t=>xy (τ t),fun t=>cap (τ t)⟩
    obtain ⟨aa,bb,mm,rr,ss,ii⟩ := physical_triangle_full_normalizer W' W0 (fun i j=>TL _ _ (WL i j))
      Z' o good s' K H Q S G frame' p (fun t=>h (τ t)) A B ag bg α lam den w dp wp
      (fun i=>v (A i)) vM (v B) l lp lamL lamP lm lz vnz vn de
      (fun i j=>TL _ _ (vL _ (ag i) j)) zB mL
    let X := fun t i=>orthogonalResidual (W' t) (hi (τ t)) (Z' t (A i))
    let Y := fun t=>orthogonalResidual (W' t) (hi (τ t)) (Z' t B)
    obtain ⟨J,θ,lc,mc,wgt,ratio,sum,tbox,zero⟩ := triangle_singleton_fixed_probe_solve X Y
      α (fun t i=>inv (τ t) (A i)) w z ap am (fun _ _=>compact_weight_positive _ _) wp zp
      (fun i=>v (A i.succ)) (v B) vM c (fun i=>aa i.succ) bb mm rr tind (ppos _ bg bz)
      (fun i=>by rw [dot_comm];exact be i.succ) cp op
    refine ⟨fN,fE,qF,norm _ bg,(fun i=>norm _ (ag i)),w,wp,wl0,LA,la0,lai,laL,ii,ss,UV.1,c,c*dot (v B) (v B),cp,mul_pos cp (ppos _ bg bz),
      opposing_macro_deficit_product_limit U P (fun t=>Z' t B) w z a K c (v B) wl0 zL
        (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t)) al a0
        (fun j=>by rw [←op];exact mL j) zB UV.1 (fun t=>(err t B bg ab).2),
      J,θ,lc,mc,wgt,ratio,sum,tbox,?_⟩
    intro E t j
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
    exact zero t j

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
