import AWGNTwoSimplexNegativeRay
import AWGNPairSingletonWithSimplexRemainder
import AWGNTriangleSingletonWithSimplexRemainder
import AWGNTwoVariableMacrosTargetEnergy
import AWGNThreeHeavyNormalProbeSpan
import AWGNEighthTriangleRegularActualEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 28000000 in
theorem eighth_actual_pair_triangle_regular_subsequence {m n f : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (D : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ai : Function.Injective A) (bi : Function.Injective B)
    (ab : ∀ i j,A i≠B j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (df : ∀ i,D≠F i)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (dm : D∈centroidBlocks C)
    (fm : ∀ i,F i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (y : Fin f→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (dz : ω D=0)
    (l : Fin 2→R) (lp : ∀ i,0<l i) (lz : coordinates (fun j=>val (A j)) l=(fun _=>0))
    (lB : Fin 3→R) (lBp : ∀ i,0<lB i) (lBm : finSum lB=1) (lBz : coordinates (fun i=>val (B i)) lB=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>val (B i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>val (B i.succ)))
    (AB : ∀ i j,dot (val (A i)) (val (B j))=0)
    (AD : ∀ i,dot (val (A i)) (val D)=0) (BD : ∀ i,dot (val (B i)) (val D)=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) := by
  classical
  let Lr := centroid_row_labels (centroidBlocks C)
  have len : Lr.length=n := (centroid_row_labels_count C).trans rank
  let p : Fin n→Fin Lr.length := Fin.cast len.symm
  let o := fun i : Fin n=>(Lr.get (p i)).1
  have om i : o i∈centroidBlocks C := (centroid_row_labels_mem_iff _ _).mp (Lr.get_mem (p i))
  let z := centroidCodeScaled X T
  let s := fun t=>(1:R)/T t
  have s0 t : 0≤s t := le_of_lt (inverse_positive_of_positive _ (ht t))
  have sl : RealConverges s 0 := inverse_diverging_scale_vanishes T ht hT
  obtain ⟨e,Sa,Ga,Sa0,Ga0,_,el,J,HE⟩ :=
    actual_centroid_frame_projection_setup C hfull reg ho X hX T K hT ht hk0 cap
  let e0 := fun i j=>Classical.choose (el (p i) j)
  have e0l i j : RealConverges (fun t=>e t (p i) j) (e0 i j) := Classical.choose_spec (el (p i) j)
  obtain ⟨I,HI⟩ := all_singular_centroid_cross_cap C hfull reg ho X hX T K cap
  have cross t (ti : I≤t) B (bm : B∈centroidBlocks C) D (dm : D∈centroidBlocks C) (ne : B≠D) :
      dot (z t B) (z t D)≤K := HI t ti B bm D dm ne
  let J0 := J+I
  let τ := fun t=>t+J0
  let W := fun t i=>e (τ t) (p i)
  have HE' t := HE (τ t) (by dsimp [τ];omega)
  have Wi t : CoordinateIndependent (W t) :=
    independent_rows_cast len.symm _ (HE' t).2.2.2.2.2.2.2
  have rot t i j : axisDefect (W t) i j=axisDefect (e (τ t)) (p i) (p j) := by
    by_cases ne : i=j
    · subst j; simp [axisDefect,W]
    · have P : p i≠p j := fun e=>ne (Fin.ext (congrArg (fun i : Fin Lr.length=>i.val) e))
      simp [axisDefect,W,ne,P]
  let Q := Sa*(K+1)
  let H := Ga*(K+1)
  have Q0 : 0≤Q := mul_nonneg (le_of_lt Sa0) (by grind)
  have H0 : 0≤H := mul_nonneg (le_of_lt Ga0) (by grind)
  have sc t : s t*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have H:=ht t;grind)
  have E1 t c : c/T t=c*s t := by dsimp [s];grind only
  have E2 t c : c/(T t*T t)=c*(s t*s t) := by
    have H : c/(T t*T t)*(T t*T t)=c :=
      AwgnFieldToolkit.div_mul_cancel (by have H:=AwgnFieldToolkit.mul_pos (ht t) (ht t);grind)
    have I := sc t
    have Eq : (c/(T t*T t)-c*(s t*s t))*(T t*T t)=0 := by grind only
    have P := congrArg (fun u : R=>u*(s t*s t)) Eq
    grind only
  have zsh : ∀ D∈centroidBlocks C,RealConverges (fun t=>s (τ t)*centroidRawProfile (z (τ t) D)) 0 :=
    fun D Dg=>convergence_after_common_tail _ _ (normalized_row_owner_profile_vanishes C X hX T ht hT D Dg) J0
  have sharpW t i j (ne : o i≠o j) :
      realAbs (axisDefect (W t) i j)≤(Ga*(s (τ t)*s (τ t)))*(K-dot (z (τ t) (o i)) (z (τ t) (o j))) := by
    rw [rot]
    have P := (HE' t).2.2.1 (p i) (p j) ne
    rwa [E2] at P
  have sharpD t i D (Dg : D∈centroidBlocks C) (ne : o i≠D) :
      realAbs (dot (W t i) (z (τ t) D))≤(Sa*s (τ t))*(K-dot (z (τ t) (o i)) (z (τ t) D)) := by
    have P := (HE' t).2.1 (p i) D Dg ne
    rwa [E1] at P
  have gc t i j : realAbs (axisDefect (W t) i j)≤(H*(s (τ t)*s (τ t)))*
      centroidRawProfile (z (τ t) (o i))*centroidRawProfile (z (τ t) (o j)) := by
    rw [rot]
    have P := (HE' t).2.2.2.2.2.1 (p i) (p j)
    rw [E2] at P
    have eqH : Ga*(s (τ t)*s (τ t))*(K+1)=H*(s (τ t)*s (τ t)) := by dsimp [H];grind only
    rwa [eqH] at P
  have xc t D (Dg : D∈centroidBlocks C) j : realAbs (dot (z (τ t) D) (W t j))≤
      (Q*s (τ t))*centroidRawProfile (z (τ t) D)*centroidRawProfile (z (τ t) (o j)) := by
    have P := (HE' t).2.2.2.2.2.2.1 (p j) D Dg
    rw [E1] at P
    have eqQ : Sa*s (τ t)*(K+1)=Q*s (τ t) := by dsimp [Q];grind only
    rwa [eqQ] at P
  have sm t : (H*(s (τ t)*s (τ t)))*finSum
      (fun i=>centroidRawProfile (z (τ t) (o i))*centroidRawProfile (z (τ t) (o i)))≤1/2 := by
    have P := (HE' t).2.2.2.2.1
    rw [E2] at P
    have Ct := cast_fin_sum len.symm (fun i=>centroidRawProfile (z (τ t) (Lr.get i).1)*centroidRawProfile (z (τ t) (Lr.get i).1))
    change finSum (fun i=>centroidRawProfile (z (τ t) (o i))*centroidRawProfile (z (τ t) (o i)))=_ at Ct
    rw [Ct]
    have eqH : Ga*(s (τ t)*s (τ t))*(K+1)=H*(s (τ t)*s (τ t)) := by dsimp [H];grind only
    rwa [eqH] at P
  have ct t D E (Dg : D∈centroidBlocks C) (Eg : E∈centroidBlocks C) (ne : D≠E) :
      dot (z (τ t) D) (z (τ t) E)≤K := cross _ (by dsimp [τ,J0];omega) D Dg E Eg ne
  have frame : PhysicalMixedFrameTail (fun t D=>z (τ t) D) W o (fun D=>D∈centroidBlocks C)
      (fun t=>s (τ t)) K H Q Sa Ga := by
    refine ⟨zsh,fun t=>s0 (τ t),H0,Q0,le_of_lt Sa0,le_of_lt Ga0,om,Wi,
      ⟨e0,fun i j=>convergence_after_common_tail _ _ (e0l i j) J0⟩,?_,?_,gc,xc,sm,sharpW,sharpD,ct⟩
    · intro t i D Dg E
      exact (HE' t).1 (p i) D Dg E
    · intro t i j E
      rw [rot]
      exact (HE' t).2.2.2.1 (p i) (p j) E
  have JL (Y : Nat→R) (x : R) (H : RealConverges Y x) := convergence_after_common_tail Y x H J0
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>z t D) 0
  have invL D (dg : D∈centroidBlocks C) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>z t D) (fun t=>w t D) 0 (ω D) (val D)
      (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  have Qp : 0<Q := AwgnFieldToolkit.mul_pos Sa0 (by grind only)
  have ep : 0<dot (val (A 0)) (val (A 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (am 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have H := mass _ dm
    rwa [dz,AwgnFieldToolkit.zero_add] at H
  let cA := l 0/l 1
  have cp : 0<cA := (dual_positive_quantities_nonzero _ _ (lp 0) (lp 1)).2.2.2
  have opp j : val (A 1) j= -(cA*val (A 0) j) := by
    have E := congrFun lz j
    unfold coordinates at E
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
    change l 0*val (A 0) j+l 1*val (A 1) j=0 at E
    have N : l 1≠0 := by have X:=lp 1;grind only
    have F := AwgnFieldToolkit.div_mul_cancel (a:=l 0) N
    have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) N
    dsimp only [cA]
    have Q := congrArg (fun x:R=>x*(1/l 1)) E
    grind only
  have on : dot (val (A 1)) (val (A 0))<0 := by
    have E : val (A 1)=(fun j=>(-cA)*val (A 0) j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_left_real]
    have H := AwgnFieldToolkit.mul_pos cp ep
    grind only
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : D∈centroidBlocks C) := L0 _ _ (invL D h).1
  have zv D (h : D∈centroidBlocks C) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨σ,ss,non⟩ := physical_synchronous_covering_compact_pairs_four (k:=1) W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) (fun _=>A) (fun _=>am) s' K H Q Sa Ga Qp frame ω val (fun _=>az)
    (fun _=>on) mass zl zv
  let pk := Classical.choice (non 0)
  let Fσ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga σ ss frame
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  obtain ⟨shr,ss0,H0,Q0,S0,G0,og,wh,_,_,_,gc',xc',sm',gs',xs',cap'⟩ := Fσ
  obtain ⟨ζ,zs,r,p',loc,po,cov,h,α,lam,LA,ap,αm,la0,maj,laL,lamp,lamL,denP,dens,_,a,a0,aL,ext,
    b,c,b0,bL,c0,cL,coeff,axis,ωB,vB,ωB0,ωBL,vBL,vBmass,vBW,vBE⟩ :=
    physical_triangle_covering_compact_packet (fun t=>W (σ t)) e0 wh (fun i j=>Lσ _ _ (Wl i j))
      o B (fun t=>Z (σ t)) (fun D=>D∈centroidBlocks C) og bm (fun t=>s' (σ t)) K H Q Sa Ga ss0 H0 Q0 S0 G0
      ω val (fun i=>val (B i)) lB lBp lBm lBz aff (fun i j=>Lσ _ _ (zv _ (bm i) j))
      (fun D hm=>Lσ _ _ (zl D hm)) (fun D hm j=>Lσ _ _ (zv D hm j)) shr gc' xc' sm' gs' xs' cap'
  let τ' := fun t=>σ (ζ t)
  have τs := strict_steps_compose_sequences σ ζ ss zs
  let ψ := fun t=>τ (τ' t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (τs t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h τ' τs
  let L2 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let W' := fun t=>W (τ' t)
  let Z' := fun t=>Z (τ' t)
  let s'' := fun t=>s' (τ' t)
  let fr' := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga τ' τs frame
  let pa := pk.rebase ζ zs
  let PA := simplex_covering_from_opposite_pair pa cA opp
  have Borth : ∀ i,dot (val (B i)) vB=0 := by
    intro i
    refine Fin.cases ?_ vBE i
    have H := congrArg (fun x=>dot vB x) lBz
    rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
    have H0 (i : Fin 2) : lB i.succ*dot vB (val (B i.succ))=0 := by rw [dot_comm vB,vBE,AwgnFieldToolkit.mul_zero]
    simp only [H0,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
    have L := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show lB 0≠0 by have V:=lBp 0;grind only)
    have T := congrArg (fun u:R=>u*(1/lB 0)) H
    rw [dot_comm]
    grind only
  let PB : SimplexCompactCovering W' e0 Z' o (fun D=>D∈centroidBlocks C) B s'' K Sa val id :=
    ⟨r,p',loc,po,cov,(fun t=>h (ζ t)),α,ap,αm,LA,la0,maj,laL,
      a,b,c,a0,aL,b0,bL,c0,cL,coeff,ext,axis,ωB,vB,ωB0,ωBL,vBL,vBmass,vBW,Borth⟩
  let E := joinVectors (fun _ : Fin 1=>val (A 0)) (fun i : Fin 2=>val (B i.succ))
  have EI : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _
    (one_row_independent_of_positive _ ep) tind (fun _ i=>AB 0 i.succ)
  have geom := physical_mixed_frame_limit_geometry W e0 Wl Z o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga frame
  have normal D (dg : D∈centroidBlocks C) := geom.2.1 D dg (val D) (fun t=>inv (τ t) D)
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (zv D dg)
  have EW i j : dot (e0 i) (E j)=0 := Fin.addCases (m:=1) (n:=2) (motive:=fun j=>dot (e0 i) (E j)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using normal _ (am 0) i)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_right] using normal _ (bm j.succ) i) j
  have aux j : dot (E j) (val D)=0 := Fin.addCases (m:=1) (n:=2) (motive:=fun j=>dot (E j) (val D)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using AD 0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_right] using BD j.succ) j
  have span u (uW : ∀ i,dot (e0 i) u=0) (uA : dot (val (A 0)) u=0)
      (uB : ∀ j : Fin 2,dot (val (B j.succ)) u=0) (uD : dot (val D) u=0) : u=(fun _=>0) := by
    apply three_heavy_with_transverse_probe_span e0 geom.1 E EI EW (val D) dp (normal D dm) aux u uW ?_ uD
    exact fun j=>Fin.addCases (m:=1) (n:=2) (motive:=fun j=>dot (E j) u=0)
      (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using uA)
      (fun j=>by simpa only [E,joinVectors,Fin.addCases_right] using uB j) j
  have route := two_simplexes_regular_negative_ray W' e0 (fun i j=>L1 _ _ (Wl i j)) Z' o
    (fun D=>D∈centroidBlocks C) A B D F am bm dm fm fi (fun i j=>Ne.symm (ab j i)) fa fb da db df
    s'' K H Q Sa Ga fr' ω val az bz dz l lp lz lB lBp lBz dp AD BD
    (fun u uw ua ub ud=>span u uw (ua 0) (fun i=>ub i.succ) ud) PA PB y (fun i j=>L2 _ _ (hvF i j))
    (fun D h=>L1 _ _ (zl D h)) (fun D h j=>L1 _ _ (zv D h j))
  rcases route with done|⟨aZero,⟨c',cp',paV⟩,bPos,pbV,yz⟩|⟨bZero,⟨c',cp',pbV⟩,aPos,paV,yz⟩
  · exact ⟨ψ,ψs,two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>L2 _ _ (hX i j)) (fun t=>T (ψ t)) A B F am bm fm ab fa fb fi
      PA.α PB.α (fun t i=>le_of_lt (PA.ap t i)) PA.am (fun t i=>le_of_lt (PB.ap t i)) PB.am φ φ0 φ1 done⟩
  · obtain ⟨δ,ds,θ,θ0,θ1,edges⟩ := divergent_pair_with_regular_singleton_and_simplex_remainder
      W' e0 (fun i j=>L1 _ _ (Wl i j)) Z' o (fun D=>D∈centroidBlocks C) s'' K H Q Sa Ga hk0
      (fun t=>inverse_positive_of_positive _ (ht _)) fr' A D am dm ai da B bm
      (fun i j=>Ne.symm (ab j i)) (fun i=>Ne.symm (db i)) val ω dz bz pa PB F fm fa (fun i=>Ne.symm (df i)) fb
      (fun i j=>by simpa only [yz] using L2 _ _ (hvF i j)) cA cp opp lB lBp lBz aZero bPos pbV c' cp' paV ep dp (AD 0)
      (fun u uw ua ud ub=>span u uw ua (fun i=>ub i.succ) ud)
      (fun D h=>L1 _ _ (zl D h)) (fun D h j=>L1 _ _ (zv D h j))
    let χ := fun t=>ψ (δ t)
    have χs := strict_steps_compose_sequences ψ δ ψs ds
    let A' := appendReservedOwner A D
    have am' i : A' i∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>A' i∈centroidBlocks C)
      (fun i=>by simpa only [A',append_reserved_owner_left] using am i)
      (fun i=>by simpa only [A',append_reserved_owner_right] using dm) i
    have ab' i j : A' i≠B j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>A' i≠B j)
      (fun i=>by simpa only [A',append_reserved_owner_left] using ab i j)
      (fun i=>by simpa only [A',append_reserved_owner_right] using db j) i
    have fa' i j : F i≠A' j := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>F i≠A' j)
      (fun j=>by simpa only [A',append_reserved_owner_left] using fa i j)
      (fun j=>by simpa only [A',append_reserved_owner_right] using Ne.symm (df i)) j
    exact ⟨χ,χs,two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (χ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t)) A' B F am' bm fm ab' fa' fb fi
      θ (fun t=>PB.α (δ t)) θ0 θ1 (fun t i=>le_of_lt (PB.ap _ i)) (fun t=>PB.am _) φ φ0 φ1 edges⟩
  · let den := fun t=>finSum (fun i=>lam t i*inv (ψ t) (B i))
    obtain ⟨δ,ds,θ,θ0,θ1,edges⟩ := divergent_triangle_with_regular_singleton_and_simplex_remainder
      W' e0 (fun i j=>L1 _ _ (Wl i j)) Z' o (fun D=>D∈centroidBlocks C) s'' K H Q Sa Ga hk0
      (fun t=>inverse_positive_of_positive _ (ht _)) fr' B D bm dm bi db A am ab
      (fun i=>Ne.symm (da i)) val ω dz az PB PA F fm fb (fun i=>Ne.symm (df i)) fa
      (fun i j=>by simpa only [yz] using L2 _ _ (hvF i j)) lB lBp lBm lBz lam den lamp lamL denP l lp lz
      bZero aPos paV c' cp' pbV tind dp (fun i=>(dot_comm _ _).trans (BD i.succ))
      (fun u uw ub ud ua=>span u uw (ua 0) ub ud)
      (fun D h=>L1 _ _ (zl D h)) (fun D h j=>L1 _ _ (zv D h j)) dens
    let χ := fun t=>ψ (δ t)
    have χs := strict_steps_compose_sequences ψ δ ψs ds
    let B' := appendReservedOwner B D
    have am' i : B' i∈centroidBlocks C := Fin.addCases (m:=3) (n:=1) (motive:=fun i=>B' i∈centroidBlocks C)
      (fun i=>by simpa only [B',append_reserved_owner_left] using bm i)
      (fun i=>by simpa only [B',append_reserved_owner_right] using dm) i
    have ba' i j : B' i≠A j := Fin.addCases (m:=3) (n:=1) (motive:=fun i=>B' i≠A j)
      (fun i=>by simpa only [B',append_reserved_owner_left] using Ne.symm (ab j i))
      (fun i=>by simpa only [B',append_reserved_owner_right] using da j) i
    have fb' i j : F i≠B' j := Fin.addCases (m:=3) (n:=1) (motive:=fun j=>F i≠B' j)
      (fun j=>by simpa only [B',append_reserved_owner_left] using fb i j)
      (fun j=>by simpa only [B',append_reserved_owner_right] using Ne.symm (df i)) j
    exact ⟨χ,χs,two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (χ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t)) B' A F am' am fm ba' fb' fa fi
      θ (fun t=>PA.α (δ t)) θ0 θ1 (fun t i=>le_of_lt (PA.ap _ i)) (fun t=>PA.am _) φ φ0 φ1 edges⟩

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
