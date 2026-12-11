import AWGNEighthFourSimplexSingletonRoutes
import AWGNDualSimplexJoinedRefs
import AWGNPhysicalDualReceiverRelativeUnordered
import AWGNEighthPhysicalTwoPairNormalized

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

theorem one_macro_external_relative {d : Nat} (U P X : Nat→Fin d→R) (K : R)
    (a : Nat→R) (a0 : ∀ t,0≤a t) (aL : RealConverges a 0)
    (e : ∀ t,dot (U t) (X t)≤K ∧
      realAbs (dot (U t) (X t)-dot (P t) (X t))≤a t*(K-dot (U t) (X t))) :
    RelativeScoreTail (fun t=>dot (U t) (X t)) (fun t=>dot (P t) (X t)) K :=
  ⟨fun t=>(e t).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,aL,limit_const 0,
    fun t=>by rw [AwgnFieldToolkit.add_zero];exact (e t).2⟩

theorem dual_simplex_external_normal {d r : Nat}
    (A : Nat→Fin (r+1)→Fin d→R) (a : Fin (r+1)→Fin d→R)
    (u : Nat→Fin (r+1)→R) (l : Fin (r+1)→R)
    (lp : ∀ i,0<l i) (lz : coordinates a l=(fun _=>0))
    (u0 : ∀ t i,0≤u t i) (uL : ∀ i,RealConverges (fun t=>u t i) 0)
    (aL : ∀ i j,RealConverges (fun t=>u t i*A t i j) (a i j))
    (V P : Nat→Fin d→R) (w : Nat→R) (L K : R) (v : Fin d→R)
    (w0 : ∀ t,0≤w t) (wL : RealConverges w L)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (e : ∀ i,RelativeScoreTail (fun t=>dot (V t) (A t i)) (fun t=>dot (P t) (A t i)) K) :
    ∀ i,dot (a i) v=0 := by
  apply positive_dependency_polar_is_orthogonal a l lp lz v
  intro i
  rw [dot_comm]
  exact normalized_relative_pair_score_nonpositive _ P (fun t=>A t i) w (fun t=>u t i) K L 0 v (a i)
    (e i) w0 (fun t=>u0 t i) wL (uL i) (AwgnFieldToolkit.mul_zero _) vL (aL i)

set_option maxHeartbeats 6500000 in
theorem eighth_physical_dual_simplex_routes {m n k p q : Nat}
    (W : Nat→Fin n→Fin (n+((p+q)+1))→R) (W0 : Fin n→Fin (n+((p+q)+1))→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+((p+q)+1))→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (p+1)→CentroidBlock m) (B : Fin (q+1)→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ab : ∀ i j,B j≠A i) (af : ∀ i j,F i≠A j) (bf : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+((p+q)+1))→R) (ω : CentroidBlock m→R)
    (la : Fin (p+1)→R) (lap : ∀ i,0<la i) (lam : finSum la=1)
    (laz : coordinates (fun i=>v (A i)) la=(fun _=>0))
    (afa : ∀ c : Fin (p+1)→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tai : CoordinateIndependent (fun i : Fin p=>v (A i.succ)))
    (lb : Fin (q+1)→R) (lbp : ∀ i,0<lb i) (lbm : finSum lb=1)
    (lbz : coordinates (fun i=>v (B i)) lb=(fun _=>0))
    (afb : ∀ c : Fin (q+1)→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0)
    (tbi : CoordinateIndependent (fun i : Fin q=>v (B i.succ)))
    (ae : ∀ i j,dot (v (A i)) (v (B j))=0)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (f : Fin k→Fin (n+((p+q)+1))→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let hW := frame.2.2.2.2.2.2.2.1
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
    ∃ α : Nat→Fin (p+1)→R,∃ β : Nat→Fin (q+1)→R,
      (∀ t i,0<α t i) ∧ (∀ t i,0<β t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,finSum (β t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
      let X := fun t i=>Z (τ t) (F i)
      (∃ x:R,0<x ∧ ∃ g : Fin (k+2)→R,
        let M : Nat→Fin (k+2)→Fin (n+((p+q)+1))→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (X t))
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (x*g i*g j)) ∨
      (∃ g : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤g i j) ∧
        let M : Nat→Fin (k+1)→Fin (n+((p+q)+1))→R := fun t=>Fin.cases (U t) (X t)
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (g i j)) ∨
      (∃ g : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤g i j) ∧
        let M : Nat→Fin (k+1)→Fin (n+((p+q)+1))→R := fun t=>Fin.cases (V t) (X t)
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (g i j)) ∨
      ((∀ i,f i=(fun _=>0)) ∧
        ∃ w u : Nat→R, (∀ t,0<w t) ∧ (∀ t,0<u t) ∧ RealConverges w 0 ∧ RealConverges u 0 ∧
        ∃ LA LB : Nat→R, (∀ t,0≤LA t) ∧ (∀ t,0≤LB t) ∧
        (∀ t i,N (τ t) (A i)≤LA t*α t i) ∧ (∀ t i,N (τ t) (B i)≤LB t*β t i) ∧
        RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*N (τ t) (A i))) 0 ∧
        RealConverges (fun t=>s (τ t)*s (τ t)*LB t*finSum (fun i=>β t i*N (τ t) (B i))) 0 ∧
        RealConverges (fun t=>1/(w t*finSum (fun i=>α t i*N (τ t) (A i)))) 0 ∧
        RealConverges (fun t=>1/(u t*finSum (fun i=>β t i*N (τ t) (B i)))) 0 ∧
        (∀ i,RealConverges (fun t=>s (τ t)/(w t*α t i)) 0) ∧
        (∀ i,RealConverges (fun t=>s (τ t)/(u t*β t i)) 0) ∧
        ∃ c g : R,0<c ∧ 0<g ∧ RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) g ∧
        ∃ J : Nat,∃ θ : Nat→Fin (p+1)→R,∃ γ : Nat→Fin (q+1)→R,∃ lam mu : Nat→R,
        (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
        RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) c ∧
        (∀ t,finSum (θ t)=lam t ∧ finSum (γ t)=mu t) ∧
        (∀ t i,0<θ t i ∧ lam t*α (t+J) i≤2*θ t i ∧ θ t i≤2*(lam t*α (t+J) i)) ∧
        (∀ t i,0<γ t i ∧ mu t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(mu t*β (t+J) i)) ∧
        ∀ t,orthogonalResidual (W (τ (t+J))) (hW (τ (t+J)))
          (fun j=>coordinates (fun i=>Z (τ (t+J)) (A i)) (θ t) j+
            coordinates (fun i=>Z (τ (t+J)) (B i)) (γ t) j)=(fun _=>0)) := by
  intro N inv hW wl vL
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hi,_,ow,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  obtain ⟨ζ,zs,ra,pa,oa,paown,ha,α,lamA,LA,ap,am,LA0,LAi,LAl,lamAP,lamAL,daP,daE,ya,
    a,a0,al,errA,e,CA,e0,eL,CA0,CAL,axA,prA,L,vA,L0,wL,vAL,mA,An,Aa⟩ :=
    physical_simplex_owner_compact_cross_packet W W0 hi WL o A Z good og ag s K H Q S G s0 H0 Q0 S0 G0
      ω v (fun i=>v (A i)) la lap lam laz afa (fun i=>vL _ (ag i)) wl vL shr coarse xc sm sharp xy cap
  have LX (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h ζ zs
  let Z1 := fun t=>Z (ζ t)
  let W1 := fun t=>W (ζ t)
  let s1 := fun t=>s (ζ t)
  obtain ⟨σ,ss,rb,pb,ob,pbown,hb,β,lamB,LB,bp,bm,LB0,LBi,LBl,lamBP,lamBL,dbP,dbE,yb,
    b,b0,bl,errB,eB,CB,eB0,eBL,CB0,CBL,axB,prB,M,vB,M0,uL,vBL,mB,Bn,Bb⟩ :=
    physical_simplex_owner_compact_cross_packet W1 W0 (fun t=>hi _) (fun i j=>LX _ _ (WL i j))
      o B Z1 good og bg s1 K H Q S G (fun t=>s0 _) H0 Q0 S0 G0 ω v (fun i=>v (B i))
      lb lbp lbm lbz afb (fun i j=>LX _ _ (vL _ (bg i) j)) (fun D g=>LX _ _ (wl D g))
      (fun D g j=>LX _ _ (vL D g j)) (fun D g=>LX _ _ (shr D g)) (fun t=>coarse (ζ t))
      (fun t=>xc (ζ t)) (fun t=>sm (ζ t)) (fun t=>sharp (ζ t)) (fun t=>xy (ζ t)) (fun t=>cap (ζ t))
  let τ := fun t=>ζ (σ t)
  have τs : StrictSteps τ := fun t=>
    Nat.lt_of_lt_of_le (zs (σ t)) (AwgnBisection.strict_steps_mono ζ zs _ _ (ss t))
  have SL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h σ ss
  have TL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h τ τs
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let α' := fun t=>α (σ t)
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α' t)
  let V := fun t=>coordinates (fun i=>Z' t (B i)) (β t)
  let P := fun t=>orthogonalResidual (fun i=>W' t (pa i)) (ha (τ t)) (U t)
  let Rb := fun t=>orthogonalResidual (fun i=>W' t (pb i)) (hb (σ t)) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Rb t) 0
  let X := fun t i=>Z' t (F i)
  have wp t : 0<w t := compact_weight_positive _ _
  have up t : 0<u t := compact_weight_positive _ _
  have PU : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Rb t)) K := by
    apply two_owner_external_cross_tail U P (fun t i=>Z' t (B i)) β (fun t i=>le_of_lt (bp t i)) bm
      (fun t i=>W' t (pb i)) (fun t=>projectionCoefficients (fun i=>W' t (pb i)) (hb (σ t)) (V t)) ob
      K S (fun t=>a (σ t)) s' (fun t=>e (σ t)) CB
      (fun t=>a0 _) (fun t=>s0 _) (fun t=>e0 _) CB0 (SL _ _ al) (SL _ _ eL) CBL
    · exact fun t i=>(errA (σ t) _ (bg i) (fun j=>ab j i)).1
    · exact fun t i=>(errA (σ t) _ (bg i) (fun j=>ab j i)).2
    · intro t i
      have H := axA (σ t) (pb i) (fun j=>by rw [pbown];exact ab j _)
      rw [pbown,dot_comm] at H
      exact H
    · exact prB
  have UX i := one_macro_external_relative U P (fun t=>X t i) K (fun t=>a (σ t))
    (fun t=>a0 _) (SL _ _ al) (fun t=>errA (σ t) _ (fg i) (af i))
  have VX i := one_macro_external_relative V Rb (fun t=>X t i) K b b0 bl
    (fun t=>errB t _ (fg i) (bf i))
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
  have fE {r : Nat} (D : Fin (r+1)→CentroidBlock m) (dg : ∀ i,good (D i))
      (dz : ∀ i,ω (D i)=0) (df : ∀ i j,F i≠D j)
      (l : Fin (r+1)→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (D i)) l=(fun _=>0))
      i j : dot (v (D j)) (f i)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun j=>v (D j)) l lp lz (f i)
    intro j
    have w0 : RealConverges (fun t=>inv t (D j)) 0 := by have H:=wl _ (dg j);rwa [dz j] at H
    exact projected_polar_from_diverging_anchor (fun t=>Z t (D j)) (fun t=>Z t (F i))
      (fun t=>inv t (D j)) _ _ K (fun t=>le_of_lt (compact_weight_positive _ _)) w0
      (vL _ (dg j)) (fL i) (fun t=>cap t _ _ (dg j) (fg i) (Ne.symm (df i j)))
  have hw t D : 0≤inv (τ t) D := le_of_lt (compact_weight_positive _ _)
  have wa i : RealConverges (fun t=>inv (τ t) (A i)) 0 := by
    have h:=TL _ _ (wl _ (ag i));rwa [az i] at h
  have wb i : RealConverges (fun t=>inv (τ t) (B i)) 0 := by
    have h:=TL _ _ (wl _ (bg i));rwa [bz i] at h
  have Ab : ∀ i,dot (v (B i)) vA=0 := dual_simplex_external_normal (fun t i=>Z' t (B i)) _
    (fun t i=>inv (τ t) (B i)) lb lbp lbz (fun t i=>hw t _) wb (fun i j=>TL _ _ (vL _ (bg i) j))
    U P w L K vA (fun t=>le_of_lt (wp t)) (SL _ _ wL) (fun j=>SL _ _ (vAL j))
    (fun i=>one_macro_external_relative U P (fun t=>Z' t (B i)) K (fun t=>a (σ t))
      (fun t=>a0 _) (SL _ _ al) (fun t=>errA (σ t) _ (bg i) (fun j=>ab j i)))
  have Ba : ∀ i,dot (v (A i)) vB=0 := dual_simplex_external_normal (fun t i=>Z' t (A i)) _
    (fun t i=>inv (τ t) (A i)) la lap laz (fun t i=>hw t _) wa (fun i j=>TL _ _ (vL _ (ag i) j))
    V Rb u M K vB (fun t=>le_of_lt (up t)) uL vBL
    (fun i=>one_macro_external_relative V Rb (fun t=>Z' t (A i)) K b b0 bl
      (fun t=>errB t _ (ag i) (fun j=>Ne.symm (ab i j))))
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H
    (fun i=>shr _ (og i)) (fun t i j=>by have H:=coarse t i j;grind only)
  have Wi := AwgnFieldProjection.orthogonal_independent W0 (fun i=>by rw [Wo];grind only) Woo
  let Ea := fun i : Fin p=>v (A i.succ)
  let Eb := fun i : Fin q=>v (B i.succ)
  have EnA (i : Fin p) := norm _ (ag i.succ)
  have EnB (i : Fin q) := norm _ (bg i.succ)
  obtain ⟨Hi,Hn⟩ := dual_simplex_fixed_normal_head W0 Wi Ea Eb tai tbi EnA EnB (fun i j=>ae i.succ j.succ)
  have route := dual_macro_fixed_line_dispatch (joinVectors W0 (joinVectors Ea Eb)) Hi U V P Rb X w u L M K vA vB f
    L0 M0 (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t)) (SL _ _ wL) uL (fun j=>SL _ _ (vAL j)) vBL
    (fun i j=>TL _ _ (fL i j)) (Hn vA An Aa (fun i=>Ab i.succ)) (Hn vB Bn (fun i=>Ba i.succ) Bb)
    (fun i=>Hn (f i) (fN i) (fun j=>fE A ag az af la lap laz i j.succ)
      (fun j=>fE B bg bz bf lb lbp lbz i j.succ)) mA mB PU UX VX
  refine ⟨τ,τs,α',β,fun t=>ap _,bp,fun t=>am _,bm,?_⟩
  rcases route with ⟨_,_,hr⟩|hr|hr|⟨LZ,MZ,FZ,vAp,c,cp,opp⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (Or.inl hr))
  · right;right;right
    have vBp : 0<dot vB vB := centroid_heavy_self_positive _
      (by simpa only [MZ,AwgnFieldToolkit.zero_add] using mB)
    have nz (x : Fin (n+((p+q)+1))→R) (xp : 0<dot x x) : ∃ j,x j≠0 := by
      apply Classical.byContradiction
      intro H
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      rw [E,AwgnFieldProjection.dot_zero_right] at xp
      grind only
    have frame' : PhysicalMixedFrameTail Z' W' o good s' K H Q S G :=
      ⟨fun D dg=>TL _ _ (shr D dg),fun t=>s0 _,H0,Q0,S0,G0,og,fun t=>hi _,
        ⟨W0,fun i j=>TL _ _ (WL i j)⟩,fun t=>ow (τ t),fun t=>eq (τ t),
        fun t=>coarse (τ t),fun t=>xc (τ t),fun t=>sm (τ t),fun t=>sharp (τ t),
        fun t=>xy (τ t),fun t=>cap (τ t)⟩
    let da := fun t=>finSum (fun i=>lamA (σ t) i*inv (τ t) (A i))
    let db := fun t=>finSum (fun i=>lamB t i*inv (τ t) (B i))
    obtain ⟨aa,_,amL,ar,aRate,aInv⟩ := physical_simplex_full_normalizer W' W0 (fun i j=>TL _ _ (WL i j))
      Z' o good s' K H Q S G frame' pa (fun t=>ha (τ t)) A (A 0) ag (ag 0) α' (fun t=>lamA (σ t)) da w
      (fun t=>daP _) wp (fun i=>v (A i)) vA (v (A 0)) la lap (fun i=>SL _ _ (lamAL i))
      (fun t=>lamAP _) lam laz (nz _ vAp) An (fun t=>daE _)
      (fun i j=>TL _ _ (vL _ (ag i) j)) (fun j=>TL _ _ (vL _ (ag 0) j)) (fun j=>SL _ _ (vAL j))
    obtain ⟨bb,_,bmL,br,bRate,bInv⟩ := physical_simplex_full_normalizer W' W0 (fun i j=>TL _ _ (WL i j))
      Z' o good s' K H Q S G frame' pb (fun t=>hb (σ t)) B (B 0) bg (bg 0) β lamB db u
      dbP up (fun i=>v (B i)) vB (v (B 0)) lb lbp lamBL lamBP lbm lbz (nz _ vBp) Bn dbE
      (fun i j=>TL _ _ (vL _ (bg i) j)) (fun j=>TL _ _ (vL _ (bg 0) j)) vBL
    have cN : c≠0 := by grind only
    have recipro : 0<1/c := inverse_positive_of_positive _ cp
    have ant j : vA j= -((1/c)*vB j) := by
      have E := div_mul_cancel (a:=1) cN
      rw [opp]
      grind only
    let XA := fun t i=>orthogonalResidual (W' t) (hi (τ t)) (Z' t (A i))
    let XB := fun t i=>orthogonalResidual (W' t) (hi (τ t)) (Z' t (B i))
    obtain ⟨Di,Dn⟩ := dual_simplex_add_common_divergence W0 Ea Eb vB tai tbi EnA EnB
      (fun i j=>ae i.succ j.succ) vBp Bn (fun i=>Ba i.succ) Bb
    obtain ⟨J,θ,γ,lmix,mmix,mix,ratio,sum,boxA,boxB,zero⟩ := rotated_dual_simplex_solve W' W0
      (fun i j=>TL _ _ (WL i j)) Wo Woo XA XB
      (fun t i j=>orthogonal_residual_spec (W' t) (hi (τ t)) (Z' t (A i)) j)
      (fun t i j=>orthogonal_residual_spec (W' t) (hi (τ t)) (Z' t (B i)) j)
      α' (fun t i=>inv (τ t) (A i)) β (fun t i=>inv (τ t) (B i)) w u
      (fun t=>ap _) bp (fun t=>am _) bm wp up Ea Eb vA vB (1/c) recipro ant
      (fun i=>aa i.succ) (fun i=>bb i.succ) amL bmL ar br Di Dn
    have wz : RealConverges w 0 := by simpa only [LZ] using SL _ _ wL
    have uz : RealConverges u 0 := by simpa only [MZ] using uL
    have OP : vB=(fun j=>(-c)*vA j) := by funext j;rw [opp];grind only
    have GP : 0<c*dot vA vA := mul_pos cp vAp
    have gap : RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (c*dot vA vA) := by
      obtain ⟨cp',er,ea,er0,ea0,erL,eaL,err⟩ := PU
      let g := fun t=>w t*u t
      have g0 t : 0≤g t := mul_nonneg (le_of_lt (wp t)) (le_of_lt (up t))
      have gL : RealConverges g 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wz uz
      have ZL := limit_dot _ _ _ _ (fun j=>SL _ _ (vAL j)) vBL
      have D : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t*Rb t j))=
          (fun t=>g t*dot (P t) (Rb t)) := by
        funext t
        rw [dot_scale_left_real,dot_scale_right_real]
        dsimp [g]
        grind only
      rw [D] at ZL
      let C := fun t=>g t*dot (U t) (V t)-g t*K
      let Pr := fun t=>g t*dot (P t) (Rb t)-g t*K
      have gKL : RealConverges (fun t=>g t*K) 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ gL (limit_const K)
      have EL : RealConverges (fun t=>g t*ea t) 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ gL eaL
      have CL : RealConverges C (dot vA vB) := by
        apply raw_score_limit_of_projected 0 _ erL EL er0 (fun t=>mul_nonneg (g0 t) (ea0 t))
        · intro t
          have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cp' t) (g0 t)
          dsimp [C]
          grind only
        · simpa only [show dot vA vB-(0:R)=dot vA vB by grind only] using (limit_sub _ _ _ _ ZL gKL : RealConverges Pr (dot vA vB-0))
        · intro t
          have E : C t-Pr t=g t*(dot (U t) (V t)-dot (P t) (Rb t)) := by dsimp [C,Pr];grind only
          rw [E,site_abs_mul_nonnegative _ _ (g0 t)]
          have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (err t) (g0 t)
          dsimp [C]
          grind only
      have E : (fun t=> -(C t))=(fun t=>w t*u t*(K-dot (U t) (V t))) := by
        funext t
        dsimp [C,g]
        grind only
      rw [←E]
      have E : -(dot vA vB)=c*dot vA vA := by rw [OP,dot_scale_right_real];grind only
      rw [←E]
      exact limit_neg _ _ CL

    refine ⟨FZ,w,u,wp,up,wz,uz,fun t=>LA (σ t),LB,fun t=>LA0 (σ t),LB0,fun t=>LAi (σ t),LBi,SL _ _ LAl,LBl,
      aInv,bInv,aRate,bRate,1/c,c*dot vA vA,recipro,GP,gap,J,θ,γ,lmix,mmix,mix,ratio,sum,boxA,boxB,fun t=>?_⟩
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute]
    exact funext (zero t)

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
