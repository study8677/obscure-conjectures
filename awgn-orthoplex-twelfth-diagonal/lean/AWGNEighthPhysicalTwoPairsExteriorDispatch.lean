import AWGNPhysicalPairFullDensityRoom
import AWGNCompactRelativeDeficitGeneral
import AWGNEighthPhysicalTwoPairNormalized
import AWGNEighthThreeCompactRays
import AWGNEighthDualSimplexRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)

/-- Fixed compact data left after the two bounded selectors. -/
structure EighthExteriorRayData {d k : Nat} (p q e : Fin d→R) (f : Fin k→Fin d→R)
    (L M : R) : Prop where
  cases :
    (0<L ∧ M=0 ∧ dot q e<0 ∧ (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0) ∧
      dot e p=0 ∧ (∀ i,dot e (f i)=0)) ∨
    (L=0 ∧ 0<M ∧ dot p e<0 ∧ (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∧
      dot e q=0 ∧ (∀ i,dot e (f i)=0)) ∨
    (L=0 ∧ M=0 ∧
      ((∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∨
       (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∨
       (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0) ∨
       (∃ c d:R,0<c ∧ 0<d ∧ (∀ j,p j= -(c*q j+d*e j)) ∧
          CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>e)) ∧ (∀ i,f i=(fun _=>0)))))

/-- Remaining synchronized scales for the exterior triple balance. -/
structure EighthPhysicalExteriorRates {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (hw : ∀ t,CoordinateIndependent (W t)) (W0 : Fin n→Fin (n+4)→R)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (s : Nat→R) (K : R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R) (L M : R) : Prop where
  orthRows : (∀ i,dot (W0 i) (W0 i)=1) ∧ (∀ i j,i≠j→dot (W0 i) (W0 j)=0)
  orthOwned : (∀ i,dot (W0 i) (v (A 0))=0) ∧ (∀ i,dot (W0 i) (v (B 0))=0)
  ownedNonzero : 0<dot (v (A 0)) (v (A 0)) ∧ 0<dot (v (B 0)) (v (B 0))
  orthLimits : (∀ E : Fin (n+4)→R,E=p ∨ E=q ∨ E=v D →
    dot (v (A 0)) E=0 ∧ dot (v (B 0)) E=0)
  shrinkA : ∃ LA : Nat→R, (∀ t,0≤LA t) ∧
    (∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i) ∧
    RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0
  shrinkB : ∃ LB : Nat→R, (∀ t,0≤LB t) ∧
    (∀ t i,centroidRawProfile (Z t (B i))≤LB t*β t i) ∧
    RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (Z t (B i)))) 0
  fullA : let F := fun t E=>orthogonalResidual (W t) (hw t) (Z t E)
    let inv := fun t E=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
    L=0 → (∀ j,RealConverges (fun t=>w t*coordinates (fun i=>F t (A i)) (α t) j) (p j)) ∧
    (∀ i j,RealConverges (fun t=>inv t (A i)*F t (A i) j) (v (A i) j)) ∧
    (∀ i,RealConverges (fun t=>inv t (A i)/(w t*α t i)) 0)
  fullB : let F := fun t E=>orthogonalResidual (W t) (hw t) (Z t E)
    let inv := fun t E=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
    M=0 → (∀ j,RealConverges (fun t=>u t*coordinates (fun i=>F t (B i)) (β t) j) (q j)) ∧
    (∀ i j,RealConverges (fun t=>inv t (B i)*F t (B i) j) (v (B i) j)) ∧
    (∀ i,RealConverges (fun t=>inv t (B i)/(u t*β t i)) 0)
  fullD : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*
    orthogonalResidual (W t) (hw t) (Z t D) j) (v D j)
  cross : let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let d := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (RealConverges (fun t=>w t*u t) 0→RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (-(dot p q))) ∧
    RealConverges (fun t=>w t*d t*(K-dot (U t) (Z t D))) (-(dot p (v D))) ∧
    RealConverges (fun t=>u t*d t*(K-dot (V t) (Z t D))) (-(dot q (v D)))

set_option maxHeartbeats 6400000 in
theorem eighth_physical_two_pairs_exterior_dispatch {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (oppA : dot (v (A 1)) (v (A 0))<0)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (dA : ∀ i,D≠A i)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (Bd : ∀ i j,B i≠A j)
    (dB : ∀ i,D≠B i)
    (bz : ∀ i,ω (B i)=0) (oppB : dot (v (B 1)) (v (B 0))<0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (relA : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (relB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (AB : dot (v (A 0)) (v (B 0))=0)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (fg : ∀ i,good (F i)) (fp : ∀ i,0<ω (F i))
    (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j) (_Fi : ∀ i j,F i=F j→i=j)
    (dF : ∀ i,F i≠D)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (own : ∀ t i D,good D→o i=D→dot (W t i) (Z t D)=0)
    (same : ∀ t i j,o i=o j→axisDefect (W t) i j=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      ∃ α β : Nat→Fin 2→R,(∀ t i,0≤α t i) ∧ (∀ t i,0≤β t i) ∧
        (∀ t,finSum (α t)=1) ∧ (∀ t,finSum (β t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
      let M : Nat→Fin (k+2)→Fin (n+4)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>Z (τ t) (F i)))
      (HasTargetDotEdges (k+1) M ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (fun i=>Z (τ t) (F i))) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (fun i=>Z (τ t) (F i))) ∨
       ∃ (L M : R) (p q : Fin (n+4)→R) (w u : Nat→R),
         (∀ t,0<w t) ∧ (∀ t,0<u t) ∧ RealConverges w L ∧ RealConverges u M ∧
         (∀ i,dot (W0 i) p=0) ∧ (∀ i,dot (W0 i) q=0) ∧
         (∀ i,dot (W0 i) (v D)=0) ∧
         (L=0→normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (A i)) (fun t=>s (τ t)) α w (v (A 0)) p) ∧
         (M=0→normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (B i)) (fun t=>s (τ t)) β u (v (B 0)) q) ∧
         EighthPhysicalExteriorRates (fun t=>W (τ t)) (fun t=>hW (τ t)) W0 (fun t=>Z (τ t))
           (fun t=>s (τ t)) K A B D α β w u v p q L M ∧
         EighthExteriorRayData p q (v D) f L M) := by
  classical
  intro N shr gc xc sm gs xs cap
  let cW := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have c0 t D : 0≤cW t D := le_of_lt (compact_weight_positive _ _)
  have cL D dg := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w t D) 0 (ω D) (v D)
    (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  obtain ⟨ζ,zs,ra,pa,oa,paown,ha,α,α0,α1,SA,SA0,αp,SAi,SAL,a,e,CA,a0,al,e0,eL,CA0,CAL,ca,Uerr,Uax,EA,EAo,EAl,LA,vA,LA0,La,Va,MA,AN,Ae,Aq⟩ :=
    physical_single_opposite_pair_full_packet_four W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      cW ω v c0 (fun D dg=>(cL D dg).1) (fun D dg=>(cL D dg).2)
      mass az oppA B bg Bd bz cB cBp relB shr gc xc sm gs xs cap
  have LX (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h ζ zs
  let Z1 := fun t=>Z (ζ t)
  let W1 := fun t=>W (ζ t)
  let s1 := fun t=>s (ζ t)
  obtain ⟨σ,ss,rb,pb,ob,pbown,hb,β,β0,β1,SB,SB0,βp,SBi,SBL,b,d,CB,b0,bl,d0,dL,CB0,CBL,cb,Verr,Vax,EB,EBo,EBl,LB,vB,LB0,Lb,Vb,MB,BN,Bq,Be⟩ :=
    physical_single_opposite_pair_full_packet_four W1 W0 (fun t=>hW (ζ t)) (fun i j=>LX _ _ (WL i j))
      o B Z1 good og bg s1 K H Q S G (fun t=>s0 (ζ t)) H0 Qp S0 G0
      (fun t D=>cW (ζ t) D) ω v (fun t D=>c0 _ _) (fun D dg=>LX _ _ (cL D dg).1)
      (fun D dg j=>LX _ _ ((cL D dg).2 j)) mass bz oppB A ag (fun i j=>Ne.symm (Bd j i))
      az cA cAp relA (fun D dg=>LX _ _ (shr D dg)) (fun t=>gc (ζ t)) (fun t=>xc (ζ t))
      (fun t=>sm (ζ t)) (fun t=>gs (ζ t)) (fun t=>xs (ζ t)) (fun t=>cap (ζ t))
  let τ := fun t=>ζ (σ t)
  have τs : StrictSteps τ := fun t=>
    Nat.lt_of_lt_of_le (zs (σ t)) (AwgnBisection.strict_steps_mono ζ zs _ _ (ss t))
  have SL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h σ ss
  have TL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h τ τs
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α (σ t))
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
  let P := fun t=>orthogonalResidual (fun i=>W (τ t) (pa i)) (ha (σ t)) (U t)
  let Qr := fun t=>orthogonalResidual (fun i=>W (τ t) (pb i)) (hb t) (V t)
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
  let X := fun t i=>Z (τ t) (F i)
  let cBv := fun t=>projectionCoefficients (fun i=>W (τ t) (pb i)) (hb t) (V t)
  have UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Qr t)) K := by
    apply two_owner_external_cross_tail U P (fun t i=>Z (τ t) (B i)) β β0 β1
      (fun t i=>W (τ t) (pb i)) cBv ob K S (fun t=>a (σ t)) (fun t=>s (τ t)) (fun t=>e (σ t)) CB
      (fun t=>a0 _) (fun t=>s0 _) (fun t=>e0 _) CB0 (SL _ _ al) (SL _ _ eL) CBL
    · exact fun t i=>(Uerr (σ t) _ (bg i) (Bd i)).1
    · exact fun t i=>(Uerr (σ t) _ (bg i) (Bd i)).2
    · intro t i
      have H := Uax (σ t) (pb i) (fun j=>by rw [pbown];exact Bd _ _)
      rw [pbown,dot_comm] at H
      exact H
    · exact cb
  have UX i : RelativeScoreTail (fun t=>dot (U t) (X t i)) (fun t=>dot (P t) (X t i)) K := by
    exact ⟨fun t=>(Uerr (σ t) _ (fg i) (Fd i)).1,fun t=>a (σ t),fun _=>0,fun t=>a0 _,
      fun _=>AwgnFieldToolkit.le_refl,SL _ _ al,limit_const 0,fun t=>by
        rw [AwgnFieldToolkit.add_zero];exact (Uerr (σ t) _ (fg i) (Fd i)).2⟩
  have VX i : RelativeScoreTail (fun t=>dot (V t) (X t i)) (fun t=>dot (Qr t) (X t i)) K := by
    exact ⟨fun t=>(Verr t _ (fg i) (FB i)).1,b,fun _=>0,b0,
      fun _=>AwgnFieldToolkit.le_refl,bl,limit_const 0,fun t=>by
        rw [AwgnFieldToolkit.add_zero];exact (Verr t _ (fg i) (FB i)).2⟩
  have normal (D : CentroidBlock m) (dg : good D) : ∀ i,dot (W0 i) (v D)=0 := by
    have mm : RealConverges (fun t=>cW t D*N t D) 1 := by
      have E : (fun t=>cW t D*N t D)=(fun _=>1) := funext (fun t=>compact_weight_profile_mass _ _)
      rw [E];exact limit_const 1
    have reorder (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
    exact normalized_physical_owner_orthogonality W W0 WL (fun t i=>N t (o i)) s Q (fun i=>shr _ (og i))
      (fun t=>Z t D) (fun t=>cW t D) (fun t=>N t D) (v D) 1
      (fun t=>c0 _ _) mm ((cL D dg).2)
      (fun t i=>by rw [←reorder Q (s t) (N t D) (N t (o i))];exact xc t D dg i)
  have ppos (D : CentroidBlock m) (dg : good D) (E : ω D=0) : 0<dot (v D) (v D) := by
    apply centroid_heavy_self_positive
    have H := mass D dg
    rwa [E,AwgnFieldToolkit.zero_add] at H
  have ofFinite i : v (F i)=(fun j=>ω (F i)*f i j) := by
    funext j
    exact limit_unique _ _ _ ((cL _ (fg i)).2 j) (limit_mul _ _ _ _ (cL _ (fg i)).1 (fl i j))
  have fNorm i j : dot (W0 j) (f i)=0 := by
    have H := normal _ (fg i) j
    rw [ofFinite,dot_scale_right_real] at H
    have E := AwgnFieldToolkit.div_mul_cancel (a:=1) (show ω (F i)≠0 by have P:=fp i;grind only)
    have P := congrArg (fun u:R=>(1/ω (F i))*u) H
    grind only
  have genericF (D : Fin 2→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
      (dis : ∀ i j,F j≠D i) (c : R) (cp : 0<c) (op : ∀ j,v (D 1) j= -(c*v (D 0) j))
      i : dot (v (D 0)) (f i)=0 := by
    have fp' j : dot (v (D j)) (f i)≤0 := by
      have h := (cL _ (dg j)).1
      rw [dz] at h
      exact projected_polar_from_diverging_anchor (fun t=>Z t (D j)) (fun t=>Z t (F i))
        (fun t=>cW t (D j)) _ _ K (fun t=>c0 _ _) h ((cL _ (dg j)).2) (fl i)
        (fun t=>cap t _ _ (dg j) (fg i) (Ne.symm (dis j i)))
    have h0 := fp' 0
    have h1 := fp' 1
    have E : v (D 1)=(fun j=>(-c)*v (D 0) j) := by funext j;rw [op];grind only
    rw [E,dot_scale_left_real] at h1
    by_cases H : dot (v (D 0)) (f i)=0
    · exact H
    · have S := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v (D 0)) (f i)) by grind only)
      grind only
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H (fun i=>shr _ (og i))
    (fun t i j=>by have P:=gc t i j;grind only)
  let L2 : Fin 2→Fin (n+4)→R := Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0))
  have L2i : CoordinateIndependent L2 := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i
      exact Fin.cases (show dot (v (A 0)) (v (A 0))≠0 by have H:=ppos _ (ag 0) (az 0);grind only)
        (fun _=>show dot (v (B 0)) (v (B 0))≠0 by have H:=ppos _ (bg 0) (bz 0);grind only) i
    · intro i j
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun H=>False.elim (H rfl)
      · exact fun _=>AB
      · exact fun _=>(dot_comm _ _).trans AB
      · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
  let Head : Fin (n+2)→Fin (n+4)→R := AwgnFieldProjection.joinVectors W0 L2
  have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join W0 L2
    (AwgnFieldProjection.orthogonal_independent W0 (fun i=>by rw [Wo];grind only) Woo) L2i
    (fun i j=>Fin.cases (normal _ (ag 0) i) (fun _=>normal _ (bg 0) i) j)
  have Kn (x : Fin (n+4)→R) (hn : ∀ j,dot (W0 j) x=0)
      (ha : dot (v (A 0)) x=0) (hb : dot (v (B 0)) x=0) i : dot (Head i) x=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_left] using hn i
    · rw [show Head (Fin.natAdd n i)=L2 i by simp only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_right]]
      exact Fin.cases ha (fun _=>hb) i
  let Y := fun t=>Z (τ t) D
  let wD := fun t=>cW (τ t) D
  have dy : RealConverges wD 0 := by
    have E:=TL _ _ (cL D dg).1
    rwa [dz] at E
  have dY j : RealConverges (fun t=>wD t*Y t j) (v D j) := TL _ _ ((cL D dg).2 j)
  have db (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (bz : ∀ i,ω (B i)=0)
      (ne : ∀ i,D≠B i) (c : R) (cp : 0<c) (rel : ∀ j,v (B 1) j= -(c*v (B 0) j)) :
      dot (v (B 0)) (v D)=0 := by
    have S i : dot (v (B i)) (v D)≤0 := by
      have bzL : RealConverges (fun t=>cW t (B i)) 0 := by
        have H:=(cL _ (bg i)).1
        rwa [bz i] at H
      have dl := (cL D dg).1
      rw [dz] at dl
      exact normalized_relative_pair_score_nonpositive _ (fun t=>Z t (B i)) (fun t=>Z t D)
        (fun t=>cW t (B i)) (fun t=>cW t D) K 0 0 _ _
        (one_macro_external_relative _ _ _ K (fun _=>0) (fun _=>AwgnFieldToolkit.le_refl) (limit_const 0)
          (fun t=>⟨cap t _ _ (bg i) dg (Ne.symm (ne i)),by
            rw [AwgnFieldToolkit.zero_mul,show dot (Z t (B i)) (Z t D)-dot (Z t (B i)) (Z t D)=0 by grind only]
            unfold realAbs
            split <;> grind only⟩))
        (fun t=>c0 t _) (fun t=>c0 t _) bzL dl (by grind only)
        ((cL _ (bg i)).2) ((cL D dg).2)
    have SE : v (B 1)=(fun j=>(-c)*v (B 0) j) := by funext j;rw [rel];grind only
    have K := S 1
    rw [SE,dot_scale_left_real] at K
    by_cases J : dot (v (B 0)) (v D)=0
    · exact J
    · have A := S 0
      have B := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v (B 0)) (v D)) by grind only)
      grind only
  have YP : ∀ i,dot (Head i) (v D)=0 := Kn _ (normal D dg) (db A ag az dA cA cAp relA) (db B bg bz dB cB cBp relB)
  have UY := one_macro_external_relative U P Y K (fun t=>a (σ t)) (fun t=>a0 _) (SL _ _ al)
    (fun t=>Uerr (σ t) D dg dA)
  have VY := one_macro_external_relative V Qr Y K b b0 bl (fun t=>Verr t D dg dB)
  have hAN : ∀ i,dot (Head i) vA=0 := Kn _ AN Ae Aq
  have hBN : ∀ i,dot (Head i) vB=0 := Kn _ BN Be Bq
  have hFN i : ∀ j,dot (Head j) (f i)=0 := Kn _ (fNorm i)
    (genericF A ag az (fun i j=>Fd j i) cA cAp relA i)
    (genericF B bg bz (fun i j=>FB j i) cB cBp relB i)
  have up t : 0<u t := compact_weight_positive _ _
  have zp t : 0<z t := compact_weight_positive _ _
  have route := eighth_two_macros_exterior_singleton_dispatch Head Hi U V P Qr X u z LA LB K vA vB (v D) f
    LA0 LB0 (fun t=>le_of_lt (up t)) (fun t=>le_of_lt (zp t)) (SL _ _ La) Lb
    (fun j=>SL _ _ (Va j)) Vb (fun i j=>TL _ _ (fl i j)) hAN hBN hFN MA MB UV UX VX
    Y wD (fun t=>c0 _ _) dy dY YP (ppos D dg dz) UY VY (fun i t=>cap (τ t) _ _ (fg i) dg (dF i))
  refine ⟨τ,τs,fun t=>α (σ t),β,fun t=>α0 _,β0,fun t=>α1 _,β1,?_⟩
  rcases route with H|H|H|residual
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr (Or.inl H))
  · right;right;right
    let Wτ := fun t=>W (τ t)
    let Zτ := fun t=>Z (τ t)
    let sτ := fun t=>s (τ t)
    have frame : PhysicalMixedFrameTail Zτ Wτ o good sτ K H Q S G :=
      ⟨fun D g=>TL _ _ (shr D g),fun t=>s0 _,H0,le_of_lt Qp,S0,G0,og,fun t=>hW _,
        ⟨W0,fun i j=>TL _ _ (WL i j)⟩,fun t=>own (τ t),fun t=>same (τ t),
        fun t=>gc (τ t),fun t=>xc (τ t),fun t=>sm (τ t),fun t=>gs (τ t),fun t=>xs (τ t),fun t=>cap (τ t)⟩
    have nonzero (x : Fin (n+4)→R) (p : 0<dot x x) : ∃ j,x j≠0 := by
      apply Classical.byContradiction
      intro N
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>N ⟨j,h⟩))
      rw [E,AwgnFieldProjection.dot_zero_right] at p
      grind only
    have posA (az : LA=0) : 0<dot vA vA := centroid_heavy_self_positive _
      (by simpa only [az,AwgnFieldToolkit.zero_add] using MA)
    have posB (bz : LB=0) : 0<dot vB vB := centroid_heavy_self_positive _
      (by simpa only [bz,AwgnFieldToolkit.zero_add] using MB)
    have PA (azero : LA=0) := physical_opposite_pair_full_normalizer Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame A ag pa (fun t=>ha (σ t)) (fun t=>α (σ t)) (fun t=>αp (σ t))
      (fun t=>α1 (σ t)) u up (fun i=>v (A i)) vA (nonzero _ (posA azero)) AN cA cAp relA
      (ppos _ (ag 0) (az 0)) (fun t=>EA (σ t)) (fun j=>SL _ _ (EAl j))
      (fun i j=>TL _ _ ((cL _ (ag i)).2 j)) (fun j=>SL _ _ (Va j)) (fun t=>EAo (σ t))
    have PB (bzero : LB=0) := physical_opposite_pair_full_normalizer Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame B bg pb hb β βp β1 z zp (fun i=>v (B i)) vB (nonzero _ (posB bzero)) BN cB cBp relB
      (ppos _ (bg 0) (bz 0)) EB EBl (fun i j=>TL _ _ ((cL _ (bg i)).2 j)) Vb EBo
    have ADA (azero : LA=0) := physical_opposite_pair_full_density_room Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame A ag pa (fun t=>ha (σ t)) (fun t=>α (σ t)) (fun t=>αp (σ t))
      (fun t=>α1 (σ t)) u up (fun i=>v (A i)) vA (nonzero _ (posA azero)) AN cA cAp relA
      (ppos _ (ag 0) (az 0)) (fun t=>EA (σ t)) (fun j=>SL _ _ (EAl j))
      (fun i j=>TL _ _ ((cL _ (ag i)).2 j)) (fun j=>SL _ _ (Va j)) (fun t=>EAo (σ t))
    have BDB (bzero : LB=0) := physical_opposite_pair_full_density_room Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame B bg pb hb β βp β1 z zp (fun i=>v (B i)) vB (nonzero _ (posB bzero)) BN cB cBp relB
      (ppos _ (bg 0) (bz 0)) EB EBl (fun i j=>TL _ _ ((cL _ (bg i)).2 j)) Vb EBo
    have fD : ∀ j,RealConverges (fun t=>wD t*orthogonalResidual (Wτ t) (hW (τ t)) (Zτ t D) j) (v D j) := by
      rcases residual with r|r|r
      · exact (BDB r.2.1).2.2.2 D dg _ dY
      · exact (ADA r.1).2.2.2 D dg _ dY
      · exact (ADA r.1).2.2.2 D dg _ dY
    have CA := compact_relative_deficit_general U Y P Y u wD K vA (v D)
      (fun t=>le_of_lt (up t)) (fun t=>c0 _ _) (by
        simpa only [AwgnFieldToolkit.mul_zero] using limit_mul _ _ _ _ (SL _ _ La) dy)
      (fun j=>SL _ _ (Va j)) dY UY
    have CB := compact_relative_deficit_general V Y Qr Y z wD K vB (v D)
      (fun t=>le_of_lt (zp t)) (fun t=>c0 _ _) (by
        simpa only [AwgnFieldToolkit.mul_zero] using limit_mul _ _ _ _ Lb dy) Vb dY VY
    refine ⟨LA,LB,vA,vB,u,z,up,zp,SL _ _ La,Lb,AN,BN,normal D dg,fun h=>⟨fun t=>αp (σ t),PA h⟩,fun h=>⟨βp,PB h⟩,?_,⟨?_⟩⟩
    · refine ⟨⟨Wo,Woo⟩,⟨normal _ (ag 0),normal _ (bg 0)⟩,
        ⟨ppos _ (ag 0) (az 0),ppos _ (bg 0) (bz 0)⟩,?_,
        ⟨fun t=>SA (σ t),fun t=>SA0 _,fun t=>SAi _,SL _ _ SAL⟩,⟨SB,SB0,SBi,SBL⟩,
        fun h=>⟨(ADA h).1,(ADA h).2.1,(ADA h).2.2.1⟩,
        fun h=>⟨(BDB h).1,(BDB h).2.1,(BDB h).2.2.1⟩,fD,?_,CA,CB⟩
      · intro E H
        rcases H with H|H|H
        · rw [H];exact ⟨Ae,Aq⟩
        · rw [H];exact ⟨Be,Bq⟩
        · rw [H];exact ⟨db A ag az dA cA cAp relA,db B bg bz dB cB cBp relB⟩
      · intro zer
        exact compact_relative_deficit_general U V P Qr u z K vA vB
          (fun t=>le_of_lt (up t)) (fun t=>le_of_lt (zp t)) zer (fun j=>SL _ _ (Va j)) Vb UV
    · rcases residual with h|h|⟨za,zb,pA,pB,ab,ae,be,pr⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨za,zb,?_⟩)
        rcases three_nonacute_compact_rays_in_normal_plane Head Hi vA vB (v D) hAN hBN YP pA pB
          (ppos D dg dz) ab ae be with h|h|h|⟨c,d,cp,dp,dep,ind,Fz⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨c,d,cp,dp,dep,ind,fun i=>Fz _ (hFN i) (pr i).1 (pr i).2.1 (pr i).2.2⟩))
  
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
