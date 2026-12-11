import AWGNFourPairsTriangleBoundedEnergySevenResidual
import AWGNFourPairsTriangleCoveringSyncSevenResidual
import AWGNFourPairsTriangleRegularRaySevenResidual
import AWGNTriangleSingletonWithSimplexFamilySevenResidual
import AWGNPairSingletonWithSimplexFamilySevenResidual
import AWGNSixHeavyNormalProbeSpanSevenResidual
import AWGNSecondUnionFrame
import AWGNThreePairEnergyRetractions
import AWGNSixPairsSingletonDivergentSevenResidual
import AWGNSixHeavyNormalProbeSpanSevenResidual
import AWGNSecondUnionFrame
import AWGNSixPairsNegativeCompactRaySevenResidual
import AWGNMixedFirstAntipodalFamilyEnergy
import AWGNEighthTriangleRegularActualEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites joinVectors)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)


private def spare_three_case (i : Fin 4) (j : Fin 3) : Fin 4 :=
  ⟨if j.val<i.val then j.val else j.val+1, by split <;> omega⟩
private theorem spare_three_case_inj : ∀ (i : Fin 4) (a b : Fin 3),spare_three_case i a=spare_three_case i b→a=b := by decide
private theorem spare_three_case_avoid : ∀ (i : Fin 4) (a : Fin 3),spare_three_case i a≠i := by decide
private theorem spare_three_case_cover : ∀ (i j : Fin 4),j=i ∨ ∃ a,j=spare_three_case i a := by decide

set_option maxHeartbeats 28000000 in
theorem fourteenth_actual_four_pairs_triangle_singleton_energy_subsequenceSevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 4→Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (D : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (dm : D∈centroidBlocks C) (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (AI : ∀ i,Function.Injective (A i)) (BI : Function.Injective B)
    (db : ∀ i,D≠B i) (ab : ∀ i j u,A i j≠B u) (fb : ∀ i j,F i≠B j)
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
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (DE : ∀ i,dot (val (A i 0)) (val D)=0)
    (l : Fin 4→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (dbv : ∀ i : Fin 2,dot (val (B i.succ)) (val D)=0)
    (bz : ∀ i,ω (B i)=0)
    (bL : Fin 3→R) (bLp : ∀ i,0<bL i) (bLm : finSum bL=1)
    (bLz : coordinates (fun j=>val (B j)) bL=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>val (B i)) c=(fun _=>0)→∀ i,c i=0)
    (EI : CoordinateIndependent (joinVectors (fun i : Fin 2=>val (B i.succ)) (fun i : Fin 4=>val (A i 0))))
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((5+f:Nat):R))*(((5+f:Nat):R))-((5+f:Nat):R))-ε≤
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
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have H := mass D dm
    rwa [dz,AwgnFieldToolkit.zero_add] at H
  rcases four_pairs_triangle_regular_ray_sevenResidual (fun t=>W (σ t)) e0 (fun i j=>Lσ _ _ (Wl i j)) (fun t=>Z (σ t)) o
    (fun D=>D∈centroidBlocks C) (fun t=>s' (σ t)) K H Q Sa Ga Fσ A am B bm F fm fi dis ab fd fb
    ω val az bz l lp lz bL bLp bLz EI D dm dz dp da db df DE dbv id (fun t=>Nat.lt_succ_self t)
    pk cA opp pb y (fun i j=>L1 _ _ (hvF i j)) (fun D h=>Lσ _ _ (zl D h)) (fun D h j=>Lσ _ _ (zv D h j))
    with edges | ⟨y0, route⟩
  · refine ⟨ψ,ψs,?_⟩
    exact four_pairs_triangle_bounded_target_energySevenResidual C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t)) A B F am bm fm dis ab fd fb fi
      (fun t i=>(pk i).α t) pb.α (fun t i j=>le_of_lt ((pk i).ap t j)) (fun t i=>(pk i).am t)
      (fun t j=>le_of_lt (pb.ap t j)) pb.am φ φ0 φ1 edges
  · have F0 i j : RealConverges (fun t=>z (ψ t) (F i) j) 0 := by simpa only [y0] using L1 _ _ (hvF i j)
    let E := joinVectors (fun i : Fin 2=>val (B i.succ)) (fun i : Fin 4=>val (A i 0))
    have geom := physical_mixed_frame_limit_geometry W e0 Wl Z o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga frame
    have norm E0 (g : E0∈centroidBlocks C) i : dot (e0 i) (val E0)=0 :=
      geom.2.1 _ g _ (fun t=>inv (τ t) E0) (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (zv _ g) i
    have En i (j : Fin 6) : dot (e0 i) (E j)=0 := by
      refine Fin.addCases (m:=2) (n:=4) ?_ ?_ j
      · intro j;simpa only [E,joinVectors,Fin.addCases_left] using norm _ (bm j.succ) i
      · intro j;simpa only [E,joinVectors,Fin.addCases_right] using norm _ (am j 0) i
    have DE' (j : Fin 6) : dot (E j) (val D)=0 := by
      refine Fin.addCases (m:=2) (n:=4) ?_ ?_ j
      · intro j;simpa only [E,joinVectors,Fin.addCases_left] using dbv j
      · intro j;simpa only [E,joinVectors,Fin.addCases_right] using DE j
    have spanFull u (uW : ∀ i,dot (e0 i) u=0) (ua : ∀ i,dot (val (A i 0)) u=0)
        (ub : ∀ i : Fin 2,dot (val (B i.succ)) u=0) (ud : dot (val D) u=0) : u=(fun _=>0) := by
      apply six_heavy_with_transverse_probe_spanSevenResidual e0 geom.1 E EI En (val D) dp (norm _ dm) DE' u uW ?_ ud
      intro j
      refine Fin.addCases (m:=2) (n:=4) ?_ ?_ j
      · intro j;simpa only [E,joinVectors,Fin.addCases_left] using ub j
      · intro j;simpa only [E,joinVectors,Fin.addCases_right] using ua j
    rcases route with ⟨wb,r,rp,vb,ka⟩ | pair
    · have span u uw ub ud (ua : ∀ i j,dot (val (A i j)) u=0) := spanFull u uw (fun i=>ua i 0) ub ud
      obtain ⟨δ,ds,θ,θ0,θ1,edges⟩ := divergent_triangle_with_regular_singleton_and_simplex_family_sevenResidual
        (fun _ : Fin 4=>1) (fun t=>W (σ t)) e0 (fun i j=>Lσ _ _ (Wl i j)) (fun t=>z (ψ t)) o
        (fun D=>D∈centroidBlocks C) (fun t=>s (ψ t)) K H Q Sa Ga hk0
        (fun t=>inverse_positive_of_positive _ (ht _)) Fσ B D bm dm BI db A am ab
        (fun i j=>Ne.symm (da i j)) dis val ω dz az pb
        (fun i=>simplex_covering_from_opposite_pair_sevenResidual (pk i) (cA i) (opp i)) F fm fb
        (fun i=>Ne.symm (df i)) fd F0 bL bLp bLm bLz lam den lamP lamL denP l lp lz wb
        (fun i=>(ka i).1) (fun i=>(ka i).2) r rp vb (independent_left_rows (joinVectors (fun i : Fin 2=>val (B i.succ)) (fun i : Fin 4=>val (A i 0))) EI) dp
        (fun i=>by rw [dot_comm]; exact dbv i) span
        (fun D h=>Lσ _ _ (zl D h)) (fun D h j=>Lσ _ _ (zv D h j)) density
      let χ := fun t=>ψ (δ t)
      have χs := strict_steps_compose_sequences ψ δ ψs ds
      let Lχ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h χ χs
      refine ⟨χ,χs,?_⟩
      have key : (4+f)+1=5+f := by omega
      rw [←key]
      exact mixed_first_dependent_simplex_family_energy (fun _ : Fin 4=>1) C hfull reg ho
        (fun t=>X (χ t)) (fun i j=>Lχ _ _ (hX i j)) (fun t=>T (χ t)) (appendReservedOwner B D) A F
        (fun i=>by refine Fin.addCases (m:=3) (n:=1) ?_ ?_ i <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact bm _; exact dm)
        am fm
        (fun i j l=>by refine Fin.addCases (m:=3) (n:=1) ?_ ?_ i <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact Ne.symm (ab _ _ _); exact da _ _)
        (fun i j=>by refine Fin.addCases (m:=3) (n:=1) ?_ ?_ i <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact Ne.symm (fb _ _); exact df _)
        (fun i j l=>Ne.symm (fd l i j)) dis fi θ (fun t i=>(pk i).α (δ t))
        θ0 θ1 (fun t i j=>le_of_lt ((pk i).ap (δ t) j)) (fun t i=>(pk i).am (δ t)) φ φ0 φ1 edges
    · obtain ⟨i,wi,r,rp,vi,cb,ck⟩ := pair
      let rest := spare_three_case i
      have restI : Function.Injective rest := fun a b h=>spare_three_case_inj i a b h
      have avoid j : rest j≠i := spare_three_case_avoid i j
      let ar : Fin 4→Nat := Fin.cases 2 (fun _=>1)
      let C0 : (i : Fin 4)→Fin (ar i+1)→CentroidBlock m :=
        Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) B (fun j=>A (rest j))
      let LL : (i : Fin 4)→Fin (ar i+1)→R :=
        Fin.cases (motive:=fun i=>Fin (ar i+1)→R) bL (fun j=>l (rest j))
      let P : ∀ i,SimplexCompactCovering (fun t=>W (σ t)) e0 (fun t=>Z (σ t)) o (fun D=>D∈centroidBlocks C) (C0 i)
          (fun t=>s (ψ t)) K Sa val id :=
        Fin.cases (motive:=fun i=>SimplexCompactCovering (fun t=>W (σ t)) e0 (fun t=>Z (σ t)) o
          (fun D=>D∈centroidBlocks C) (C0 i) (fun t=>s (ψ t)) K Sa val id) pb
          (fun j=>simplex_covering_from_opposite_pair_sevenResidual (pk (rest j)) (cA (rest j)) (opp (rest j)))
      have gm a : ∀ b,C0 a b∈centroidBlocks C :=
        Fin.cases (motive:=fun a=>∀ b,C0 a b∈centroidBlocks C) bm (fun j=>am (rest j)) a
      have gz a : ∀ b,ω (C0 a b)=0 := Fin.cases (motive:=fun a=>∀ b,ω (C0 a b)=0) bz (fun j=>az (rest j)) a
      have ga a : ∀ b d,C0 a b≠A i d :=
        Fin.cases (motive:=fun a=>∀ b d,C0 a b≠A i d) (fun b d=>Ne.symm (ab i d b)) (fun j b d=>dis _ _ (avoid j) b d) a
      have gd a : ∀ b,C0 a b≠D :=
        Fin.cases (motive:=fun a=>∀ b,C0 a b≠D) (fun b=>Ne.symm (db b)) (fun j b=>Ne.symm (da (rest j) b)) a
      have gf u a : ∀ b,F u≠C0 a b :=
        Fin.cases (motive:=fun a=>∀ b,F u≠C0 a b) (fb u) (fun j=>fd u (rest j)) a
      have gg a b : a≠b→∀ d e,C0 a d≠C0 b e := by
        refine Fin.cases (motive:=fun a=>a≠b→∀ d e,C0 a d≠C0 b e) ?_ ?_ a
        · exact Fin.cases (motive:=fun b=>(0:Fin 4)≠b→∀ d e,C0 0 d≠C0 b e)
            (fun h=>False.elim (h rfl)) (fun j _ d e=>Ne.symm (ab (rest j) e d)) b
        · intro a
          exact Fin.cases (motive:=fun b=>a.succ≠b→∀ d e,C0 a.succ d≠C0 b e)
            (fun _ d e=>ab (rest a) d e)
            (fun b h=>dis _ _ (fun eq=>h (congrArg Fin.succ (restI eq)))) b
      have LLp a : ∀ b,0<LL a b :=
        Fin.cases (motive:=fun a=>∀ b,0<LL a b) bLp (fun j=>lp (rest j)) a
      have LLz a : coordinates (fun b=>val (C0 a b)) (LL a)=(fun _=>0) :=
        Fin.cases (motive:=fun a=>coordinates (fun b=>val (C0 a b)) (LL a)=(fun _=>0)) bLz (fun j=>lz (rest j)) a
      have wp a : 0<(P a).weight := Fin.cases (motive:=fun a=>0<(P a).weight) cb.1 (fun j=>(ck (rest j) (avoid j)).1) a
      have vp a : ∀ b,(P a).val b=0 := Fin.cases (motive:=fun a=>∀ b,(P a).val b=0) cb.2 (fun j=>(ck (rest j) (avoid j)).2) a
      have span u uw ua ud (uc : ∀ a b,dot (val (C0 a b)) u=0) := by
        apply spanFull u uw ?_ (fun b=>uc 0 b.succ) ud
        intro b
        rcases spare_three_case_cover i b with h|⟨j,h⟩
        · rwa [h]
        · rw [h];exact uc j.succ (0:Fin 2)
      obtain ⟨δ,ds,θ,θ0,θ1,edges⟩ := divergent_pair_with_regular_singleton_and_simplex_family_sevenResidual ar
        (fun t=>W (σ t)) e0 (fun i j=>Lσ _ _ (Wl i j)) (fun t=>z (ψ t)) o
        (fun D=>D∈centroidBlocks C) (fun t=>s (ψ t)) K H Q Sa Ga hk0 (fun t=>inverse_positive_of_positive _ (ht _))
        Fσ (A i) D (am i) dm (AI i) (da i) C0 gm ga gd gg val ω dz gz (pk i) P F fm
          (fun a b=>fd a i b) (fun a=>Ne.symm (df a)) gf F0 (cA i) (cp i) (opp i) LL LLp LLz wi wp vp r rp vi (pos i) dp (DE i)
          span (fun D h=>Lσ _ _ (zl D h)) (fun D h j=>Lσ _ _ (zv D h j))
      let χ := fun t=>ψ (δ t)
      have χs := strict_steps_compose_sequences ψ δ ψs ds
      let Lχ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h χ χs
      refine ⟨χ,χs,?_⟩
      have key : (4+f)+1=5+f := by omega
      rw [←key]
      exact mixed_first_dependent_simplex_family_energy ar C hfull reg ho
        (fun t=>X (χ t)) (fun i j=>Lχ _ _ (hX i j)) (fun t=>T (χ t)) (appendReservedOwner (A i) D) C0 F
        (fun a=>by refine Fin.addCases (m:=2) (n:=1) ?_ ?_ a <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact am i _; exact dm)
        gm fm
        (fun a b l=>by refine Fin.addCases (m:=2) (n:=1) ?_ ?_ a <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact Ne.symm (ga b l _); exact Ne.symm (gd b l))
        (fun a b=>by refine Fin.addCases (m:=2) (n:=1) ?_ ?_ a <;> intro q <;> simp only [append_reserved_owner_left,append_reserved_owner_right]; exact Ne.symm (fd b i _); exact df _)
        (fun a b l=>Ne.symm (gf l a b)) gg fi θ (fun t i=>(P i).α (δ t))
        θ0 θ1 (fun t i j=>le_of_lt ((P i).ap (δ t) j)) (fun t i=>(P i).am (δ t)) φ φ0 φ1 edges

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
