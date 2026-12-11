import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsSingletonEnergy
import AWGNFourteenthActualFivePairsTwoRegularBeginSevenResidual
import AWGNSimplexFamilyHalfplaneTerminalSevenResidual
import AWGNFivePairsOneRegularOpposedSingleClosedSevenResidual
import AWGNDependentFamilySubtargetEnergy
import AWGNMixedDependentFamilySubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

structure FivePairsOneRegularMultiMacroPacketSevenResidual {m n f : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (A : Fin 5→Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (s : Nat→R) (K : R) where
  W : Nat→Fin n→Fin (n+7)→R
  W0 : Fin n→Fin (n+7)→R
  WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)
  o : Fin n→CentroidBlock m
  H : R
  Q : R
  Sa : R
  Ga : R
  frame : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q Sa Ga
  pk : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o (fun D=>D∈base) (A i) s K Sa v id
  c : Fin 5→R
  cp : ∀ i,0<c i
  op : ∀ i j,v (A i 1) j= -(c i*v (A i 0) j)
  iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)
  iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)
  yf : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)
  two : ∃ r t : Fin 5,r≠t ∧ (pk r).weight=0 ∧ (pk t).weight=0

set_option maxHeartbeats 14000000 in
theorem fourteenth_actual_five_pairs_one_regular_beginSevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L : List (AwgnFieldProjection.VectorBlock R (n+7))} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (val : CentroidBlock m→Fin (n+7)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (ei : CoordinateIndependent (fun i=>val (A i 1)))
    (ed0 : ∀ i,dot (val (A i 0)) (val D)=0)
    (ed1 : ∀ i,dot (val (A i 1)) (val D)=0)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠A j a) (df : ∀ i,D≠F i) (y : Fin f→Fin (n+7)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
      Nonempty (FivePairsOneRegularMultiMacroPacketSevenResidual (centroidBlocks C) ω val A F y
        (fun t=>centroidCodeScaled X T (σ t)) (fun t=>(1:R)/T (σ t)) K)) := by
  classical
  let Lr := centroid_row_labels (centroidBlocks C)
  have len : Lr.length=n := (centroid_row_labels_count C).trans rank
  let p : Fin n→Fin Lr.length := Fin.cast len.symm
  let o := fun i : Fin n=>(Lr.get (p i)).1
  have om i : o i∈centroidBlocks C := (centroid_row_labels_mem_iff _ _).mp (Lr.get_mem (p i))
  let z := centroidCodeScaled X T
  let s := fun t=>(1:R)/T t
  have s0 t : 0≤s t := le_of_lt (inverse_positive_of_positive _ (ht t))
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
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>z t D) 0
  have invL D (dg : D∈centroidBlocks C) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>z t D) (fun t=>w t D) 0 (ω D) (val D)
      (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  have Qp : 0<Q := AwgnFieldToolkit.mul_pos Sa0 (by grind only)
  have pos i : 0<dot (val (A i 0)) (val (A i 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (ag i 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
  let cA := fun i=>l i 0/l i 1
  have cp i : 0<cA i := (dual_positive_quantities_nonzero _ _ (lp i 0) (lp i 1)).2.2.2
  have opp i j : val (A i 1) j= -(cA i*val (A i 0) j) := by
    have E := congrFun (lz i) j
    unfold coordinates at E
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
    change l i 0*val (A i 0) j+l i 1*val (A i 1) j=0 at E
    have N : l i 1≠0 := by have U:=lp i 1;grind only
    have D := AwgnFieldToolkit.div_mul_cancel (a:=l i 0) N
    have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) N
    dsimp only [cA]
    have Q := congrArg (fun x:R=>x*(1/l i 1)) E
    grind only
  have on i : dot (val (A i 1)) (val (A i 0))<0 := by
    have E : val (A i 1)=(fun j=>(-cA i)*val (A i 0) j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_left_real]
    have H := AwgnFieldToolkit.mul_pos (cp i) (pos i)
    grind only
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : D∈centroidBlocks C) := L0 _ _ (invL D h).1
  have zv D (h : D∈centroidBlocks C) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨σ,ss,non⟩ := physical_synchronous_covering_compact_pairs_universalResidual W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) A ag s' K H Q Sa Ga Qp frame ω val az on mass zl zv
  let pk0 := fun i=>Classical.choice (non i)
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (ss t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  let Fσ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga σ ss frame
  let pk := fun i=>(pk0 i).rebase id (fun t=>Nat.lt_succ_self t)
  let Wσ := fun t=>W (σ t)
  let Zσ := fun t=>z (ψ t)
  let sσ := fun t=>s (ψ t)
  let good := fun D=>D∈centroidBlocks C
  let pks := fun i=>simplex_covering_from_opposite_pair_sevenResidual (pk i) (cA i) (opp i)
  let pick : Fin 5→Sigma (fun _ : Fin 5=>Fin 2) := fun i=>⟨i,1⟩
  let invLσ := fun D h=>Lσ _ _ (zl D h)
  let vLσ := fun D h j=>Lσ _ _ (zv D h j)
  let YL := fun i j=>L1 _ _ (hvF i j)
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have P := mass D dg
    rwa [dz,AwgnFieldToolkit.zero_add] at P
  have path := simplex_family_halfplane_terminal_sevenResidual (k:=4+f) (by omega) (fun _ : Fin 5=>2)
    Wσ e0 (fun i j=>Lσ _ _ (Wl i j)) Zσ o good A ag dis F fm fi fd sσ K H Q Sa Ga Fσ ω val az l lp lz
    pick ei D dg dz dp da df ed1 id (fun t=>Nat.lt_succ_self t) pks y YL invLσ vLσ
  rcases path with Ed | ⟨r,r0,pos0,c,cp0,cv,bd,yd,be,ye⟩ | two
  · refine ⟨ψ,ψs,Or.inl ?_⟩
    exact dependent_family_subtarget_energy (fun _ : Fin 5=>1) (by omega)
      C hfull reg ho (fun t=>X (ψ t)) (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t)) A F ag fm
      (fun i j k=>Ne.symm (fd k i j)) dis fi (fun t i=>(pk i).α t) (fun t i j=>le_of_lt ((pk i).ap t j))
      (fun t i=>(pk i).am t) φ φ0 φ1 Ed
  · have be' i (_ : i≠r) j : dot (val (A j 1)) (pk i).val=0 := be j i
    have ye' i j : dot (val (A j 1)) (y i)=0 := ye j i
    obtain ⟨η,es,γ,γp,γm,edges⟩ := five_pairs_one_regular_opposed_single_closed_sevenResidual Wσ e0
      (fun i j=>Lσ _ _ (Wl i j)) Zσ o good sσ K H Q Sa Ga hk0 (fun t=>inverse_positive_of_positive _ (ht (ψ t))) Fσ
      A D ag ai dg da dis val ω az dz pk cA cp opp pos dp ed0 (fun i=>val (A i 1)) (fun _=>rfl) ei ed1
      l lp lz F fm fi fd df y YL r r0 pos0 c cp0 cv be' bd ye' yd invLσ vLσ
    let χ := fun t=>ψ (η t)
    have cs := strict_steps_compose_sequences ψ η ψs es
    let ix := spare_four_of_fiveSevenResidual r
    let M := appendReservedOwner (A r) D
    have mm i : M i∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>M i∈centroidBlocks C)
      (fun i=>by simpa only [M,append_reserved_owner_left] using ag r i)
      (fun _=>by simpa only [M,append_reserved_owner_right] using dg) i
    have dm E (ea : ∀ i,E≠A r i) (ed : E≠D) j : E≠M j :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun j=>E≠M j)
        (fun i=>by simpa only [M,append_reserved_owner_left] using ea i)
        (fun _=>by simpa only [M,append_reserved_owner_right] using ed) j
    refine ⟨χ,cs,Or.inl ?_⟩
    exact mixed_first_dependent_simplex_subtarget_energy (target:=4+f) (fun _ : Fin 4=>1)
      C hfull reg ho (fun t=>X (χ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) χ cs) (fun t=>T (χ t))
      M (fun i=>A (ix i)) F mm (fun i=>ag (ix i)) fm
      (fun i j k=>Ne.symm (dm _ (dis _ _ (spare_four_of_five_avoidsSevenResidual r j) k) (Ne.symm (da (ix j) k)) i))
      (fun i j=>Ne.symm (dm _ (fd j r) (Ne.symm (df j)) i))
      (fun i j k=>Ne.symm (fd k (ix i) j))
      (fun i j ne=>dis _ _ (fun e=>ne (spare_four_of_five_injectiveSevenResidual r _ _ e))) fi
      γ (fun t i=>(pk (ix i)).α (η t)) (fun t i=>le_of_lt (γp t i)) γm
      (fun t i j=>le_of_lt ((pk (ix i)).ap (η t) j)) (fun t i=>(pk (ix i)).am (η t)) φ φ0 φ1 edges
  · exact ⟨ψ,ψs,Or.inr ⟨⟨Wσ,e0,(fun i j=>Lσ _ _ (Wl i j)),o,H,Q,Sa,Ga,Fσ,pk,cA,cp,opp,invLσ,vLσ,YL,two⟩⟩⟩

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
