import AWGNFourteenthFivePairSelectors
import AWGNSixHeavyNormalProbeSpanSevenResidual
import AWGNFourPairsTriangleCoveringSyncSevenResidual
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFourteenthActualFourPairsTriangleSingletonSevenResidual
import AWGNSimplexFamilyCompactLineRoutesSevenResidual
import AWGNDependentFamilyCompactLineShortEnergy
import AWGNFiveSimplexRankOneDoubleClosedSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites joinVectors)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 28000000 in
theorem fourteenth_actual_four_pairs_triangle_energy_subsequenceSevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 4→Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (AI : ∀ i,Function.Injective (A i)) (BI : Function.Injective B)
    (ab : ∀ i j u,A i j≠B u) (fb : ∀ i j,F i≠B j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b) (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+7)→R) (y : Fin f→Fin (n+7)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 4→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (bz : ∀ i,ω (B i)=0)
    (bL : Fin 3→R) (bLp : ∀ i,0<bL i) (bLm : finSum bL=1)
    (bLz : coordinates (fun j=>val (B j)) bL=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>val (B i)) c=(fun _=>0)→∀ i,c i=0)
    (EI : CoordinateIndependent (joinVectors (fun i : Fin 2=>val (B i.succ)) (fun i : Fin 4=>val (A i 1))))
    (oAB : ∀ i j k,dot (val (A i j)) (val (B k))=0)
    (oAA : ∀ i j,i≠j→∀ a b,dot (val (A i a)) (val (A j b))=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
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
    have H := mass _ (am i 0)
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
  obtain ⟨σ,ss,non,pb,lam,den,lamP,lamL,denP,density⟩ := four_pairs_triangle_covering_sync_sevenResidual
    W e0 Wl Z o (fun D=>D∈centroidBlocks C) A am B bm s' K H Q Sa Ga Qp frame ω val az on mass
      bL bLp bLm bLz aff zl zv
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (ss t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  let Fσ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga σ ss frame
  let pk := Classical.choice non
  let ar : Fin 5→Nat := Fin.cases 2 (fun _=>1)
  let D : (i : Fin 5)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) B A
  let wt : (i : Fin 5)→Fin (ar i+1)→R :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) bL l
  let Wσ := fun t=>W (σ t)
  let Zσ := fun t=>z (ψ t)
  let sσ := fun t=>s (ψ t)
  let good := fun D=>D∈centroidBlocks C
  let pks : ∀ i,SimplexCompactCovering Wσ e0 Zσ o good (D i) sσ K Sa val id :=
    Fin.cases (motive:=fun i=>SimplexCompactCovering Wσ e0 Zσ o good (D i) sσ K Sa val id)
      pb (fun i=>simplex_covering_from_opposite_pair_sevenResidual (pk i) (cA i) (opp i))
  let pick : Fin 6→Sigma (fun i : Fin 5=>Fin (ar i+1)) :=
    Fin.addCases (m:=2) (n:=4) (fun i=>⟨0,i.succ⟩) (fun (i : Fin 4)=>⟨i.succ,1⟩)
  let E := joinVectors (fun i : Fin 2=>val (B i.succ)) (fun i : Fin 4=>val (A i 1))
  have Eleft (j : Fin 2) : E (Fin.castAdd 4 j)=val (B j.succ) := by
    unfold E joinVectors
    rw [Fin.addCases_left]
  have Eright (j : Fin 4) : E (Fin.natAdd 2 j)=val (A j 1) := by
    unfold E joinVectors
    rw [Fin.addCases_right]
  have EqPick : (fun i=>val (D (pick i).1 (pick i).2))=E := by
    funext i
    refine Fin.addCases (m:=2) (n:=4) (motive:=fun i=>val (D (pick i).1 (pick i).2)=E i) ?_ ?_ i
    · intro j
      have z : pick (Fin.castAdd 4 j)=⟨0,j.succ⟩ := by unfold pick;rw [Fin.addCases_left]
      rw [z,Eleft]
      rfl
    · intro j
      have z : pick (Fin.natAdd 2 j)=⟨j.succ,1⟩ := by unfold pick;rw [Fin.addCases_right]
      rw [z,Eright]
      rfl
  have dg i : ∀ j,good (D i j) :=
    Fin.cases (motive:=fun i=>∀ j,good (D i j)) bm am i
  have di i : Function.Injective (D i) :=
    Fin.cases (motive:=fun i=>Function.Injective (D i)) BI AI i
  have ddis : ∀ i j,i≠j→∀ a b,D i a≠D j b := by
    intro i j
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,D i a≠D j b) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>(0:Fin 5)≠j→∀ a b,D 0 a≠D j b) ?_ ?_ j
      · intro h;exact False.elim (h rfl)
      · exact fun j _ a b=>Ne.symm (ab j b a)
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,D i.succ a≠D j b) ?_ ?_ j
      · exact fun _ a b=>ab i a b
      · exact fun j h=>dis i j (fun e=>h (congrArg Fin.succ e))
  have dzg i : ∀ j,ω (D i j)=0 :=
    Fin.cases (motive:=fun i=>∀ j,ω (D i j)=0) bz az i
  have wf i : ∀ j,0<wt i j :=
    Fin.cases (motive:=fun i=>∀ j,0<wt i j) bLp lp i
  have wz i : coordinates (fun j=>val (D i j)) (wt i)=(fun _=>0) :=
    Fin.cases (motive:=fun i=>coordinates (fun j=>val (D i j)) (wt i)=(fun _=>0)) bLz lz i
  have fdis i j : ∀ k,F i≠D j k :=
    Fin.cases (motive:=fun j=>∀ k,F i≠D j k) (fb i) (fd i) j
  have invLσ := fun D h=>Lσ _ _ (zl D h)
  have vLσ := fun D h j=>Lσ _ _ (zv D h j)
  have YL i j := L1 _ _ (hvF i j)
  have geom := physical_mixed_frame_limit_geometry Wσ e0 (fun i j=>Lσ _ _ (Wl i j)) Zσ o good sσ K H Q Sa Ga Fσ
  have Eo i j : dot (e0 i) (E j)=0 := by
    rw [←EqPick]
    exact geom.2.1 _ (dg (pick j).1 (pick j).2) _ (fun t=>compactSiteWeight (fun _ : Fin 1=>Zσ t (D (pick j).1 (pick j).2)) 0)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vLσ _ (dg _ _)) i
  obtain ⟨rCap,route⟩ := simplex_family_compact_line_routes_sevenResidual (fun i=>ar i+1) Wσ e0
    (fun i j=>Lσ _ _ (Wl i j)) Zσ o good D dg ddis F fm fi fdis sσ K H Q Sa Ga Fσ ω val dzg wt wf wz pick
    (by rw [EqPick];exact EI) id (fun t=>Nat.lt_succ_self t) pks y YL invLσ vLσ
  have short (q : R) (g : Fin (5+f)→R) (q0 : 0≤q)
      (route : (∀ i j,i≠j→RealConverges (fun t=>dot (SimplexLineRawSevenResidual Zσ id D F (fun i=>(pks i).α) t i)
        (SimplexLineRawSevenResidual Zσ id D F (fun i=>(pks i).α) t j)) (q*g i*g j)) ∨
      (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges
        (fun t=>dot (SimplexLineRawSevenResidual Zσ id D F (fun i=>(pks i).α) t i)
          (SimplexLineRawSevenResidual Zσ id D F (fun i=>(pks i).α) t j)) h)) :
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (ψ t)*T (ψ t)) (X (ψ t)) := by
    apply dependent_family_compact_line_short_energy (target:=4+f) ar (by omega) (by omega) C hfull reg ho
      (fun t=>X (ψ t)) (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t)) D F dg fm
      (fun i j k=>Ne.symm (fdis k i j)) ddis fi (fun t i=>(pks i).α t)
      (fun t i j=>le_of_lt ((pks i).ap t j)) (fun t i=>(pks i).am t) K q q0 g φ φ0 φ1
    · exact rCap
    · exact route
  rcases route with ⟨q,g,q0,lim⟩|h|⟨i,j,x,c,ij,xp,xW,xE,iz,jz,neg,vl',yz,oth⟩
  · exact ⟨ψ,ψs,short q g q0 (Or.inl lim)⟩
  · exact ⟨ψ,ψs,short 0 (fun _=>0) AwgnFieldToolkit.le_refl (Or.inr h)⟩
  · have ready i : (pks i).weight=0→Nonempty (CenteredSimplexPhysicalRates Wσ e0 Zσ o good
          (D i) sσ K H Q Sa Ga Fσ val (pks i)) := by
      refine Fin.cases (motive:=fun i=>(pks i).weight=0→Nonempty (CenteredSimplexPhysicalRates Wσ e0 Zσ o good
          (D i) sσ K H Q Sa Ga Fσ val (pks i))) ?_ ?_ i
      · intro hz
        exact physical_divergent_density_simplex_centered_rates Wσ e0 (fun i j=>Lσ _ _ (Wl i j))
          Zσ o good B bm sσ K H Q Sa Ga Fσ val pb hz lam bL den bLp bLm bLz lamP denP lamL
          density (fun i=>vLσ _ (bm i))
      · intro i hz
        exact physical_divergent_pair_centered_rates_sevenResidual Wσ e0 (fun i j=>Lσ _ _ (Wl i j))
          Zσ o good (A i) (am i) sσ K H Q Sa Ga Fσ val (pk i) hz (cA i) (cp i) (opp i) (pos i)
          (fun j=>vLσ _ (am i j))
    have tailI i : CoordinateIndependent (fun j : Fin (ar i)=>val (D i j.succ)) := by
      refine Fin.cases (motive:=fun i=>CoordinateIndependent (fun j : Fin (ar i)=>val (D i j.succ))) ?_ ?_ i
      · exact independent_left_rows E EI
      · intro i
        have p : 0<dot (val (A i 1)) (val (A i 1)) := by
          apply centroid_heavy_self_positive
          have H := mass _ (am i 1)
          rwa [az,AwgnFieldToolkit.zero_add] at H
        have e : (fun j : Fin 1=>val (A i j.succ))=(fun _=>val (A i 1)) :=
          funext (fun j=>congrArg (fun k=>val (A i k.succ)) (Subsingleton.elim j 0))
        change CoordinateIndependent (fun j : Fin 1=>val (A i j.succ))
        rw [e]
        exact one_row_independent_of_positive _ p
    have tailOr : ∀ i j,i≠j→∀ (a : Fin (ar i)) (b : Fin (ar j)),dot (val (D i a.succ)) (val (D j b.succ))=0 := by
      intro i j
      refine Fin.cases (motive:=fun i=>i≠j→∀ (a : Fin (ar i)) (b : Fin (ar j)),dot (val (D i a.succ)) (val (D j b.succ))=0) ?_ ?_ i
      · refine Fin.cases (motive:=fun j=>(0:Fin 5)≠j→∀ (a : Fin 2) (b : Fin (ar j)),dot (val (B a.succ)) (val (D j b.succ))=0) ?_ ?_ j
        · intro h;exact False.elim (h rfl)
        · intro j _ a b
          rw [dot_comm]
          exact oAB j b.succ a.succ
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→∀ (a : Fin 1) (b : Fin (ar j)),dot (val (A i a.succ)) (val (D j b.succ))=0) ?_ ?_ j
        · exact fun _ a b=>oAB i a.succ b.succ
        · exact fun j h a b=>oAA i j (fun e=>h (congrArg Fin.succ e)) a.succ b.succ
    have xEO i : dot (E i) x=0 := by
      rw [←congrFun EqPick i]
      exact xE i
    have xx : ∀ i (j : Fin (ar i)),dot x (val (D i j.succ))=0 := by
      intro i
      refine Fin.cases (motive:=fun i=>∀ j : Fin (ar i),dot x (val (D i j.succ))=0) ?_ ?_ i
      · intro j
        let j' : Fin 2 := j
        have h := (dot_comm x (E (Fin.castAdd 4 j'))).trans (xEO (Fin.castAdd 4 j'))
        rw [Eleft j'] at h
        exact h
      · intro i j
        let j' : Fin 1 := j
        have eq : j'=(0:Fin 1) := Subsingleton.elim j' 0
        have h := (dot_comm x (E (Fin.natAdd 2 i))).trans (xEO (Fin.natAdd 2 i))
        rw [Eright i] at h
        change dot x (val (A i j'.succ))=0
        rw [eq]
        exact h
    have span (u : Fin (n+7)→R) (uW : ∀ i,dot (e0 i) u=0) (uD : ∀ i (j : Fin (ar i)),dot (val (D i j.succ)) u=0) (ux : dot x u=0) : u=(fun _=>0) := by
      apply six_heavy_with_transverse_probe_spanSevenResidual e0 geom.1 E EI Eo x xp xW xEO u uW ?_ ux
      intro j
      refine Fin.addCases (m:=2) (n:=4) (motive:=fun j=>dot (E j) u=0) ?_ ?_ j
      · intro i
        rw [Eleft i]
        exact uD 0 i
      · intro i
        rw [Eright i]
        let z0 : Fin 1 := 0
        exact uD i.succ z0
    have FC i j : RealConverges (fun t=>Zσ t (F i) j) 0 := by simpa only [yz] using YL i j
    let ix := spare_three_of_fiveSevenResidual i j
    have ki k : ix k≠i := (spare_three_of_five_validSevenResidual i j k ij).1
    have kj k : ix k≠j := (spare_three_of_five_validSevenResidual i j k ij).2
    have ixI : Function.Injective ix := fun a b h=>spare_three_of_five_injectiveSevenResidual i j a b ij h
    obtain ⟨η,es,θ,θ0,θ1,edges⟩ := five_simplex_rank_one_double_closed_sevenResidual ar Wσ e0
      (fun i j=>Lσ _ _ (Wl i j)) Zσ o good sσ K H Q Sa Ga hk0
      (fun t=>inverse_positive_of_positive _ (ht (ψ t))) Fσ D dg di ddis F fm fdis FC val ω dzg wt wf wz
      pks ready x xp (fun i=>c (Fin.castAdd f i)) i j ij iz jz neg vl' oth tailI tailOr xx span invLσ vLσ
    let χ := fun t=>ψ (η t)
    have cs := strict_steps_compose_sequences ψ η ψs es
    let M : Fin ((ar i+1)+(ar j+1))→CentroidBlock m := Fin.addCases (D i) (D j)
    have mm d : M d∈centroidBlocks C := Fin.addCases (m:=ar i+1) (n:=ar j+1) (motive:=fun d=>M d∈centroidBlocks C)
      (fun a=>by simpa only [M,Fin.addCases_left] using dg i a) (fun b=>by simpa only [M,Fin.addCases_right] using dg j b) d
    have mk d k e : M d≠D (ix k) e := Fin.addCases (m:=ar i+1) (n:=ar j+1) (motive:=fun d=>M d≠D (ix k) e)
      (fun a=>by simpa only [M,Fin.addCases_left] using ddis i _ (Ne.symm (ki k)) a e)
      (fun b=>by simpa only [M,Fin.addCases_right] using ddis j _ (Ne.symm (kj k)) b e) d
    have mf d e : M d≠F e := Fin.addCases (m:=ar i+1) (n:=ar j+1) (motive:=fun d=>M d≠F e)
      (fun a=>by simpa only [M,Fin.addCases_left] using Ne.symm (fdis e i a))
      (fun b=>by simpa only [M,Fin.addCases_right] using Ne.symm (fdis e j b)) d
    have mkWidth : (ar i+1)+(ar j+1)=(ar i+ar j+1)+1 := by omega
    have baseKey : (3+f)+1=4+f := by omega
    have Lower := mixed_first_dependent_simplex_family_energy (a:=ar i+(ar j+1)) (fun k : Fin 3=>ar (ix k))
      C hfull reg ho (fun t=>X (χ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) χ cs) (fun t=>T (χ t))
      (fun d=>M (Fin.cast (by omega) d)) (fun k=>D (ix k)) F (fun d=>mm _) (fun k=>dg (ix k)) fm
      (fun d k e=>mk _ k e) (fun d e=>mf _ e) (fun k d e=>Ne.symm (fdis e (ix k) d))
      (fun a b ne=>ddis _ _ (fun h=>ne (ixI h))) fi
      (fun t d=>θ t (Fin.cast (by omega) d)) (fun t k=>(pks (ix k)).α (η t))
      (fun t d=>θ0 t _) (fun t=>(cast_fin_sum (show ar i+(ar j+1)+1=(ar i+1)+(ar j+1) by omega) (θ t)).trans (θ1 t))
      (fun t k j=>le_of_lt ((pks (ix k)).ap (η t) j)) (fun t k=>(pks (ix k)).am (η t)) φ φ0 φ1
    have joinEq t : coordinates (fun d : Fin (ar i+(ar j+1)+1)=>centroidCodeScaled (fun t=>X (χ t)) (fun t=>T (χ t)) t
        (M (Fin.cast (by omega) d))) (fun d=>θ t (Fin.cast (by omega) d))=
        coordinates (fun d=>Zσ (η t) (M d)) (θ t) := by
      funext j
      exact cast_fin_sum (by omega) (fun d=>θ t d*Zσ (η t) (M d) j)
    apply Exists.intro χ
    refine ⟨cs,?_⟩
    rw [←baseKey]
    apply Lower
    simp only [joinEq]
    have siteEq t D0 : centroidCodeScaled (fun t=>X (χ t)) (fun t=>T (χ t)) t D0=Zσ (η t) D0 := rfl
    simpa only [siteEq,M] using edges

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
