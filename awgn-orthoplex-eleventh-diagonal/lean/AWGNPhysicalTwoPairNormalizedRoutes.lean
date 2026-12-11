import AWGNPhysicalTwoOppositePairsScores
import AWGNPhysicalPairCompactFullPacket
import AWGNNormalizedPhysicalPairPacket
import AWGNCommonLineCoordinates
import AWGNSecondPhysicalNormalLimits
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)


set_option maxHeartbeats 5200000 in
theorem physical_two_opposite_pairs_normalized_routes {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (oppA : dot (v (A 1)) (v (A 0))<0)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (Bd : ∀ i j,B i≠A j)
    (bz : ∀ i,ω (B i)=0) (oppB : dot (v (B 1)) (v (B 0))<0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (relA : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (relB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (AB : dot (v (A 0)) (v (B 0))=0)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+3)→R)
    (fg : ∀ i,good (F i)) (fp : ∀ i,0<ω (F i))
    (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j) (Fi : ∀ i j,F i=F j→i=j)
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
      let M : Nat→Fin (k+2)→Fin (n+3)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>Z (τ t) (F i)))
      ((∃ z:R,0<z ∧ ∃ h : Fin (k+2)→R,
        (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) ∧
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (z*h i*h j)) ∨
       (∃ h : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤h i j) ∧
        let P : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (U t) (fun i=>Z (τ t) (F i))
        ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) (h i j)) ∨
       (∃ h : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤h i j) ∧
        let P : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (V t) (fun i=>Z (τ t) (F i))
        ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) (h i j)) ∨
       ((∀ i, f i=(fun _=>0)) ∧
        ∃ w u : Nat→R, (∀ t,0<w t) ∧ (∀ t,0<u t) ∧ RealConverges w 0 ∧ RealConverges u 0 ∧
        ∃ x : Fin (n+3)→R, ∃ a b : R, 0<dot x x ∧ a*b<0 ∧
          (∀ i,dot (W0 i) x=0) ∧ dot (v (A 0)) x=0 ∧ dot (v (B 0)) x=0 ∧
        normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (A i)) (fun t=>s (τ t)) α w (v (A 0)) (fun j=>a*x j) ∧
        normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (B i)) (fun t=>s (τ t)) β u (v (B 0)) (fun j=>b*x j) ∧
        (∀ t,dot (U t) (V t)≤K) ∧
        RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (-(dot x x*a*b)) ∧
        (∃ L : Nat→R, (∀ t,0≤L t) ∧ (∀ t i,N (τ t) (A i)≤L t*α t i) ∧
         RealConverges (fun t=>s (τ t)*s (τ t)*L t*finSum (fun i=>α t i*N (τ t) (A i))) 0) ∧
        (∃ L : Nat→R, (∀ t,0≤L t) ∧ (∀ t i,N (τ t) (B i)≤L t*β t i) ∧
         RealConverges (fun t=>s (τ t)*s (τ t)*L t*finSum (fun i=>β t i*N (τ t) (B i))) 0))) := by
  classical
  intro N shr gc xc sm gs xs cap
  let cW := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have c0 t D : 0≤cW t D := le_of_lt (compact_weight_positive _ _)
  have cL D dg := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w t D) 0 (ω D) (v D)
    (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  obtain ⟨ζ,zs,ra,pa,oa,paown,ha,α,α0,α1,SA,SA0,αp,SAi,SAL,a,e,CA,a0,al,e0,eL,CA0,CAL,ca,Uerr,Uax,EA,EAo,EAl,LA,vA,LA0,La,Va,MA,AN,Ae,Aq⟩ :=
    physical_single_opposite_pair_full_packet W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      cW ω v c0 (fun D dg=>(cL D dg).1) (fun D dg=>(cL D dg).2)
      mass az oppA B bg Bd bz cB cBp relB shr gc xc sm gs xs cap
  have LX (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h ζ zs
  let Z1 := fun t=>Z (ζ t)
  let W1 := fun t=>W (ζ t)
  let s1 := fun t=>s (ζ t)
  obtain ⟨σ,ss,rb,pb,ob,pbown,hb,β,β0,β1,SB,SB0,βp,SBi,SBL,b,d,CB,b0,bl,d0,dL,CB0,CBL,cb,Verr,Vax,EB,EBo,EBl,LB,vB,LB0,Lb,Vb,MB,BN,Bq,Be⟩ :=
    physical_single_opposite_pair_full_packet W1 W0 (fun t=>hW (ζ t)) (fun i j=>LX _ _ (WL i j))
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
  let GV : Fin (k+2)→Fin (n+3)→R := Fin.cases vA (Fin.cases vB f)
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
  have nrm i : ∀ j,dot (W0 j) (GV i)=0 :=
    Fin.cases AN (fun i=>Fin.cases BN fNorm i) i
  have eN i : dot (v (A 0)) (GV i)=0 :=
    Fin.cases Ae (fun i=>Fin.cases Be (genericF A ag az (fun i j=>Fd j i) cA cAp relA) i) i
  have qN i : dot (v (B 0)) (GV i)=0 :=
    Fin.cases Aq (fun i=>Fin.cases Bq (genericF B bg bz (fun i j=>FB j i) cB cBp relB) i) i
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H (fun i=>shr _ (og i))
    (fun t i j=>by have P:=gc t i j;grind only)
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  obtain ⟨x,h,xp,eq⟩ := two_normal_references_force_common_line W0 Rot rot (v (A 0)) (v (B 0))
    (ppos _ (ag 0) (az 0)) (ppos _ (bg 0) (bz 0)) (normal _ (ag 0)) (normal _ (bg 0)) AB GV nrm eN qN
  let jA : Fin (k+2) := 0
  let jB : Fin (k+2) := (0:Fin (k+1)).succ
  let jF (i : Fin k) : Fin (k+2) := i.succ.succ
  have na (E : LA=0) : h jA≠0 := by
    intro h0
    have VV : vA=(fun _=>0) := by funext j;have M:=eq jA j;change vA j=_ at M;rw [h0,AwgnFieldToolkit.zero_mul] at M;exact M
    rw [E,AwgnFieldToolkit.zero_add,VV] at MA
    have H : coordSize (fun _ : Fin (n+3)=>(0:R))=0 := by
      simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
    grind only
  have nb (E : LB=0) : h jB≠0 := by
    intro h0
    have VV : vB=(fun _=>0) := by funext j;have M:=eq jB j;change vB j=_ at M;rw [h0,AwgnFieldToolkit.zero_mul] at M;exact M
    rw [E,AwgnFieldToolkit.zero_add,VV] at MB
    have H : coordSize (fun _ : Fin (n+3)=>(0:R))=0 := by
      simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
    grind only
  have xLf i j : RealConverges (fun t=>X t i j) (h (jF i)*x j) := by
    have H := TL _ _ (fl i j)
    have E := eq (jF i) j
    change f i j=_ at E
    rwa [E] at H
  have pL j : RealConverges (fun t=>u t*P t j) (h jA*x j) := by
    have H := SL _ _ (Va j)
    have E := eq jA j
    change vA j=_ at E
    rwa [E] at H
  have qL j : RealConverges (fun t=>z t*Qr t j) (h jB*x j) := by
    have H := Vb j
    have E := eq jB j
    change vB j=_ at E
    rwa [E] at H
  have routes := two_macro_shared_line_routes U V P Qr X X K u z LA LB (h jA) (h jB) x (fun i=>h (jF i)) xp
    LA0 LB0 (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
    (SL _ _ La) Lb na nb pL qL xLf xLf UV UX VX
  refine ⟨τ,τs,fun t=>α (σ t),β,fun t=>α0 _,β0,fun t=>α1 _,β1,?_⟩
  rcases routes with ⟨_,hL⟩|hA|hB|⟨_,_,_,FZ⟩
  · left
    refine ⟨dot x x,xp,Fin.cases (h jA/LA) (Fin.cases (h jB/LB) (fun i=>h (jF i))),?_,hL⟩
    intro i j
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases (fun ne=>False.elim (ne rfl)) (fun i=>?_) j
      exact Fin.cases (fun _=>UV.1) (fun j _=>(UX j).1) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · refine Fin.cases ?_ (fun i=>?_) i
        · intro _ t
          change dot (V t) (U t)≤K
          rw [dot_comm]
          exact UV.1 t
        · intro _ t
          change dot (X t i) (U t)≤K
          rw [dot_comm]
          exact (UX i).1 t
      · refine Fin.cases ?_ (fun i=>?_) i
        · exact Fin.cases (fun ne=>False.elim (ne rfl)) (fun j _=>(VX j).1) j
        · refine Fin.cases ?_ (fun j=>?_) j
          · intro _ t
            change dot (X t i) (V t)≤K
            rw [dot_comm]
            exact (VX i).1 t
          · intro ne t
            by_cases H : F i=F j
            · exact False.elim (ne (congrArg (fun x : Fin k=>x.succ.succ) (Fi _ _ H)))
            · exact cap (τ t) _ _ (fg i) (fg j) H
  · right;left
    exact one_macro_on_common_line_clique U X x (h jA/LA) (fun i=>h (jF i)) hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2 xLf
  · right;right;left
    exact one_macro_on_common_line_clique V X x (h jB/LB) (fun i=>h (jF i)) hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2 xLf
  · rename_i haZ hbZ hAB
    right;right;right
    have finiteZero i : f i=(fun _=>0) := by
      funext j
      have E := eq (jF i) j
      change f i j=_ at E
      rw [FZ,AwgnFieldToolkit.zero_mul] at E
      exact E
    have eqA : vA=(fun j=>h jA*x j) := funext (eq jA)
    have eqB : vB=(fun j=>h jB*x j) := funext (eq jB)
    have commonZero (y : Fin (n+3)→R) (P : dot y vA=0) : dot y x=0 := by
      rw [eqA,dot_scale_right_real] at P
      by_cases E : dot y x=0
      · exact E
      · have Q := AwgnFieldToolkit.div_mul_cancel (a:=1) (na haZ)
        have B := congrArg (fun t:R=>(1/h jA)*t) P
        grind only
    have xn i := commonZero _ (AN i)
    have xe := commonZero _ Ae
    have xq := commonZero _ Aq
    have nonzero (z : Fin (n+3)→R) (k : R) (kn : k≠0) (Z : z=(fun j=>k*x j)) : ∃ j,z j≠0 := by
      apply Classical.byContradiction
      intro N
      have E : x=(fun _=>0) := by
        funext j
        have A : z j=0 := Classical.byContradiction (fun h=>N ⟨j,h⟩)
        rw [Z] at A
        have Q := AwgnFieldToolkit.div_mul_cancel (a:=1) kn
        have B := congrArg (fun t:R=>(1/k)*t) A
        grind only
      have J := xp
      rw [E,AwgnFieldProjection.dot_zero_right] at J
      grind only
    let Wτ := fun t=>W (τ t)
    let Zτ := fun t=>Z (τ t)
    let sτ := fun t=>s (τ t)
    have frame : PhysicalMixedFrameTail Zτ Wτ o good sτ K H Q S G :=
      ⟨fun D g=>TL _ _ (shr D g),fun t=>s0 _,H0,le_of_lt Qp,S0,G0,og,fun t=>hW _,
        ⟨W0,fun i j=>TL _ _ (WL i j)⟩,fun t=>own (τ t),fun t=>same (τ t),
        fun t=>gc (τ t),fun t=>xc (τ t),fun t=>sm (τ t),fun t=>gs (τ t),fun t=>xs (τ t),fun t=>cap (τ t)⟩
    have up t : 0<u t := compact_weight_positive _ _
    have zp t : 0<z t := compact_weight_positive _ _
    have uL : RealConverges u 0 := by simpa only [haZ] using SL _ _ La
    have zL : RealConverges z 0 := by simpa only [hbZ] using Lb
    have PA := physical_opposite_pair_full_normalizer Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame A ag pa (fun t=>ha (σ t)) (fun t=>α (σ t)) (fun t=>αp (σ t))
      (fun t=>α1 (σ t)) u up (fun i=>v (A i)) vA (nonzero _ _ (na haZ) eqA) AN cA cAp relA
      (ppos _ (ag 0) (az 0)) (fun t=>EA (σ t)) (fun j=>SL _ _ (EAl j))
      (fun i j=>TL _ _ ((cL _ (ag i)).2 j)) (fun j=>SL _ _ (Va j)) (fun t=>EAo (σ t))
    have PB := physical_opposite_pair_full_normalizer Wτ W0 (fun i j=>TL _ _ (WL i j)) Zτ o good
      sτ K H Q S G frame B bg pb hb β βp β1 z zp (fun i=>v (B i)) vB (nonzero _ _ (nb hbZ) eqB) BN cB cBp relB
      (ppos _ (bg 0) (bz 0)) EB EBl (fun i j=>TL _ _ ((cL _ (bg i)).2 j)) Vb EBo
    refine ⟨finiteZero,u,z,up,zp,uL,zL,x,h jA,h jB,xp,hAB,xn,xe,xq,
      ⟨fun t=>αp _,?_⟩,⟨βp,?_⟩,UV.1,?_,⟨fun t=>SA (σ t),fun t=>SA0 _,fun t=>SAi _,SL _ _ SAL⟩,
      ⟨SB,SB0,SBi,SBL⟩⟩
    · rw [←eqA]
      exact PA
    · rw [←eqB]
      exact PB
    · rw [←line_dot_product x (h jA) (h jB),←eqA,←eqB]
      obtain ⟨capUV,er,ea,er0,ea0,erL,eaL,err⟩ := UV
      let g := fun t=>u t*z t
      have g0 t : 0≤g t := mul_nonneg (le_of_lt (up t)) (le_of_lt (zp t))
      have gL : RealConverges g 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ uL zL
      have ZL := limit_dot _ _ _ _ (fun j=>SL _ _ (Va j)) Vb
      have D : (fun t=>dot (fun j=>u t*P t j) (fun j=>z t*Qr t j))=
          (fun t=>g t*dot (P t) (Qr t)) := by
        funext t
        rw [dot_scale_left_real,dot_scale_right_real]
        dsimp [g]
        grind only
      rw [D] at ZL
      let C := fun t=>g t*dot (U t) (V t)-g t*K
      let Pr := fun t=>g t*dot (P t) (Qr t)-g t*K
      have gKL : RealConverges (fun t=>g t*K) 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ gL (limit_const K)
      have EL : RealConverges (fun t=>g t*ea t) 0 := by
        simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ gL eaL
      have CL : RealConverges C (dot vA vB) := by
        apply raw_score_limit_of_projected 0 _ erL EL er0 (fun t=>mul_nonneg (g0 t) (ea0 t))
        · intro t
          have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (capUV t) (g0 t)
          dsimp [C]
          grind only
        · simpa only [show dot vA vB-(0:R)=dot vA vB by grind only] using (limit_sub _ _ _ _ ZL gKL : RealConverges Pr (dot vA vB-0))
        · intro t
          have E : C t-Pr t=g t*(dot (U t) (V t)-dot (P t) (Qr t)) := by dsimp [C,Pr];grind only
          rw [E,site_abs_mul_nonnegative _ _ (g0 t)]
          have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (err t) (g0 t)
          dsimp [C]
          grind only
      have E : (fun t=> -(C t))=(fun t=>u t*z t*(K-dot (U t) (V t))) := by
        funext t
        dsimp [C,g]
        grind only
      rw [←E]
      exact limit_neg _ _ CL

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
