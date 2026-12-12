import AWGNEighthTriangleSingletonRoutes
import AWGNPhysicalDualReceiverRelativeFiniteUnordered
import AWGNRescaledProjectionLimits
import AWGNPhysicalTriangleSingletonRoutes
import AWGNPhysicalDualReceiverUnorderedFiniteReciprocals
import AWGNSingletonPhysicalReceiverRates
import AWGNDualFiniteReceiverBounds
import AWGNFourInteriorRawScoreEnergy
import AWGNBoundedMacroAllScoresEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4600000 in
theorem eighth_actual_triangle_singleton_subsequence {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 3→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ j,B≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i,F i≠B)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0)
    (rb : r B=0) (rf : ∀ i,r (F i)=i.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0) (fp : ∀ i,0<ω (F i))
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>val (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>val (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>val (A i.succ)))
    (AB : ∀ i,dot (val (A i)) (val B)=0)
    (covers : ∀ D∈centroidBlocks C,(∀ i,D≠A i)→D≠B→∃ i,D=F i)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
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
  have Qp : 0<Q := AwgnFieldToolkit.mul_pos Sa0 (by grind)
  have Q0 : 0≤Q := le_of_lt Qp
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
  obtain ⟨σ,σs,α,αp,α1,out⟩ := eighth_physical_triangle_singleton_routes W e0
    (fun i j=>JL _ _ (e0l i j)) (fun t=>z (τ t)) o (fun D=>D∈centroidBlocks C) (fun t=>s (τ t))
    K H Q Sa Ga frame A B F am bm fm Bd Fd FB val ω l lp lm lz aff tind AB az bz fp mass f
    (fun i j=>JL _ _ (hvF i j)) (fun D dg=>JL _ _ (invL D dg).1) (fun D dg j=>JL _ _ ((invL D dg).2 j))
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (σs t) J0
  let Y := fun t=>X (ψ t)
  let S := fun t=>T (ψ t)
  have YL i j := limit_along_strict_steps _ _ (hX i j) ψ ψs
  rcases out with cl|cl|⟨fN,fA,fB,bN,aN,wa,wap,wal,LA,LA0,LAi,LAL,invA,rateA,UV,c,g,cp,gp,gap,J,θ,lam,mu,
    massMix,ratio,θsum,θcmp,zero⟩
  · exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho Y YL S A F am fm r ra rf α
      (fun t i=>le_of_lt (αp t i)) α1 φ φ0 φ1 cl⟩
  · obtain ⟨E,Ct,D,N,sc,ls,ss⟩ := cl
    have ed := finite_selector_lift_target (fun t=>coordinates (fun i=>z (ψ t) (A i)) (α t))
      (fun t i=>z (ψ t) (F i)) E Ct D N sc ls ss
    exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho Y YL S A F am fm r ra rf α
      (fun t i=>le_of_lt (αp t i)) α1 φ φ0 φ1 ed⟩
  · let η := fun t=>σ (t+J)
    let χ := fun t=>ψ (t+J)
    have χs : StrictSteps χ := by
      intro t
      change ψ (t+J)<ψ (t+1+J)
      have E : t+1+J=t+J+1 := by omega
      rw [E]
      exact ψs (t+J)
    let Y' := fun t=>X (χ t)
    let T' := fun t=>T (χ t)
    let Z' := centroidCodeScaled Y' T'
    have zReindex t D : Z' t D=z (χ t) D := by rfl
    let W' := fun t=>W (η t)
    let s' := fun t=>s (χ t)
    let α' := fun t=>α (t+J)
    let LA' := fun t=>LA (t+J)
    let wb := fun t=>inv (χ t) B
    let N := fun t D=>centroidRawProfile (Z' t D)
    let LB := fun t=>N t B
    let b := fun _ : Fin 1=>B
    let β : Nat→Fin 1→R := fun _ _=>1
    let γ : Nat→Fin 1→R := fun t _=>mu t
    have χL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h χ χs
    have shift (X : Nat→R) (x : R) (h : RealConverges X x) := convergence_after_common_tail X x h J
    have ηL (X : Nat→R) (x : R) (h : RealConverges X x) := shift _ _ (limit_along_strict_steps X x h σ σs)
    have fL i j : RealConverges (fun t=>Z' t (F i) j) (f i j) := χL _ _ (hvF i j)
    obtain ⟨Fmax,Fp,Fbound⟩ := finite_receiver_profiles_have_uniform_bound Z' F f fL
    have shrB : RealConverges (fun t=>s' t*LB t) 0 := ηL _ _ (zsh B bm)
    have bmass t : finSum (β t)=1 := by
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)+0=1
      grind only
    have gmass t : finSum (γ t)=mu t := by
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change mu t+(0:R)=mu t
      grind only
    have bprofile t : finSum (fun i=>β t i*N t (b i))=LB t := by
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)*LB t+0=LB t
      grind only
    have xr t : coordinates (fun i=>Z' t (b i)) (β t)=Z' t B := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)*Z' t B j+0=Z' t B j
      grind only
    have yr t : coordinates (fun i=>Z' t (b i)) (γ t)=(fun j=>mu t*Z' t B j) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change mu t*Z' t B j+0=mu t*Z' t B j
      grind only
    have LBp t : 0<LB t := by
      have H : 1≤LB t := site_profile_ge_one (fun _ : Fin 1=>Z' t B) 0
      grind only
    have LBl : RealConverges (fun t=>s' t*s' t*LB t*finSum (fun i=>β t i*N t (b i))) 0 := by
      have L := limit_mul _ _ _ _ shrB shrB
      rw [AwgnFieldToolkit.zero_mul] at L
      have E : (fun t=>(s' t*LB t)*(s' t*LB t))=(fun t=>s' t*s' t*LB t*finSum (fun i=>β t i*N t (b i))) := by
        funext t;rw [bprofile];grind only
      rwa [E] at L
    have wbL : RealConverges wb 0 := by
      have H := χL _ _ ((invL B bm).1)
      rwa [bz] at H
    have rates := singleton_physical_receiver_rates (fun t=>Z' t B) s' shrB
    have rateB : ∀ i : Fin 1,RealConverges (fun t=>s' t/(wb t*β t i)) 0 := rates.2.2
    have invB : RealConverges (fun t=>1/(wb t*finSum (fun i=>β t i*N t (b i)))) 1 := rates.2.1
    have gap' : RealConverges (fun t=>wa (t+J)*wb t*
        (K-dot (coordinates (fun i=>Z' t (A i)) (α' t)) (coordinates (fun i=>Z' t (b i)) (β t)))) g := by
      rw [show (fun t=>wa (t+J)*wb t*(K-dot (coordinates (fun i=>Z' t (A i)) (α' t)) (coordinates (fun i=>Z' t (b i)) (β t))))=
        (fun t=>wa (t+J)*wb t*(K-dot (coordinates (fun i=>Z' t (A i)) (α' t)) (Z' t B))) by funext t;rw [xr]]
      exact shift _ _ gap
    have sum' t : finSum (θ t)+finSum (γ t)=1 := by rw [θsum,gmass];exact (massMix t).2.2
    let src : Fin (3+1)→CentroidBlock m := Fin.addCases A b
    let wt : Nat→Fin (3+1)→R := fun t=>Fin.addCases (θ t) (γ t)
    have wm t : finSum (wt t)=1 := by
      rw [AwgnFieldProjection.finSum_partition]
      simpa only [wt,Fin.addCases_left,Fin.addCases_right] using sum' t
    have coord t : coordinates (fun i=>Z' t (src i)) (wt t)=
      (fun j=>coordinates (fun i=>Z' t (A i)) (θ t) j+coordinates (fun i=>Z' t (b i)) (γ t) j) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition]
      simp only [src,wt,Fin.addCases_left,Fin.addCases_right]
    let U := fun t=>coordinates (fun j=>Z' t (src j)) (wt t)
    let P := fun t=>orthogonalResidual (W' t) (Wi (η t)) (U t)
    let Qr := fun t i=>orthogonalResidual (W' t) (Wi (η t)) (Z' t (F i))
    have UF i : RelativeScoreTail (fun t=>dot (U t) (Z' t (F i))) (fun t=>dot (P t) (Qr t i)) K := by
      have wL j l : RealConverges (fun t=>W' t j l) (e0 j l) := ηL _ _ (JL _ _ (e0l j l))
      obtain ⟨M,Mp,Mbound⟩ := moving_owner_finite_receiver_uniform_dot W' e0
        (fun t=>Z' t (F i)) (f i) wL (fL i)
      have H := physical_dual_balanced_receiver_relative_finite_unordered W' (fun t=>Wi (η t)) Z' o
        A b (F i) (fun D=>D∈centroidBlocks C) om am (fun _=>bm) (fm i)
        (fun j _=>Ne.symm (Bd j)) (fun j=>Ne.symm (Fd i j)) (fun _=>Ne.symm (FB i))
        α' θ β γ s' (fun t=>wa (t+J)) wb lam mu LA' LB
        K Sa H Q Ga Fmax M c g 0 1
        (le_of_lt Sa0) (AwgnFieldToolkit.mul_pos Ga0 (by grind only)) Q0 (le_of_lt Ga0) Fp (le_of_lt Mp) cp gp
        (fun t=>inverse_positive_of_positive _ (ht (χ t))) (fun t=>wap (t+J))
        (fun t=>compact_weight_positive _ _) (fun t=>(massMix t).1) (fun t=>(massMix t).2.1) (fun t=>(massMix t).2.2)
        (source_profile_majorant_strict 0 Z' A α' LA' (fun t=>le_of_lt (αp (t+J) 0)) (fun t=>LAi (t+J) 0))
        LBp (fun t j=>αp (t+J) j) (fun _ _=>by grind only) (fun t=>α1 (t+J)) bmass
        (fun t j=>le_of_lt (θcmp t j).1) (fun t _=>le_of_lt (massMix t).2.1) sum'
        (fun t j=>⟨(θcmp t j).2.1,(θcmp t j).2.2⟩)
        (fun t _=>by dsimp [β,γ];have H:=(massMix t).2.1;grind only)
        (χL _ _ sl) (shift _ _ wal) wbL (fun j=>shift _ _ (rateA j)) rateB ratio gap'
        (fun j jg=>ηL _ _ (zsh j jg)) (shift _ _ LAL) LBl (shift _ _ invA) invB
        (fun t j=>LAi (t+J) j) (fun t _=>by dsimp [N,LB,b,β];grind only)
        (fun t j na nb=>by obtain ⟨i,E⟩:=covers (o j) (om j) na (nb 0);rw [E];exact Fbound t i)
        (fun t=>Fbound t i) Mbound
        (fun t=>gc (η t)) (fun t=>xc (η t)) (fun t=>sm (η t))
        (fun t=>sharpW (η t)) (fun t=>sharpD (η t)) (fun t=>ct (η t))
      simpa only [U,P,Qr,coord,dot_add_left_real] using H
    have ret i : r (src i)=0 := Fin.addCases
      (fun i=>by simpa only [src,Fin.addCases_left] using ra i)
      (fun _=>by simpa only [src,b,Fin.addCases_right] using rb) i
    have mem i : src i∈centroidBlocks C := Fin.addCases
      (fun i=>by simpa only [src,Fin.addCases_left] using am i)
      (fun _=>by simpa only [src,b,Fin.addCases_right] using bm) i
    have wt0 t i : 0≤wt t i := Fin.addCases
      (fun j=>by simpa only [wt,Fin.addCases_left] using le_of_lt (θcmp t j).1)
      (fun j=>by simpa only [wt,γ,Fin.addCases_right] using le_of_lt (massMix t).2.1) i
    have wL j l : RealConverges (fun t=>W' t j l) (e0 j l) := ηL _ _ (JL _ _ (e0l j l))
    obtain ⟨eu,eo⟩ := physical_owner_orthonormal_limit W' e0 wL
      (fun t i=>centroidRawProfile (Z' t (o i))) s' H
      (fun i=>ηL _ _ (zsh (o i) (om i))) (fun t i j=>by
        have D := gc (η t) i j
        let a := centroidRawProfile (Z' t (o i))
        let b := centroidRawProfile (Z' t (o j))
        have E : H*(s' t*a)*(s' t*b)=(H*(s' t*s' t))*a*b := by grind only
        change realAbs (axisDefect (W' t) i j)≤H*(s' t*a)*(s' t*b)
        rw [E]
        exact D)
    have ei : CoordinateIndependent e0 := AwgnFieldProjection.orthogonal_independent e0
      (fun i=>by rw [eu];grind only) eo
    have QL i := limit_orthogonal_residual_at_normal W' e0 (fun t=>Z' t (F i)) (f i)
      wL (fL i) (fun t=>Wi (η t)) ei (fN i)
    let ref : Fin 3→Fin (n+4)→R := Fin.cases (val B) (fun i=>val (A i.succ))
    have pp : 0<dot (val B) (val B) := centroid_heavy_self_positive _
      (by have J:=mass B bm;rwa [bz,AwgnFieldToolkit.zero_add] at J)
    have ri : CoordinateIndependent ref := append_singleton_orthogonal_basis _ _ tind pp
      (fun i=>(dot_comm _ _).trans (AB i.succ))
    let Head : Fin (n+3)→Fin (n+4)→R := AwgnFieldProjection.joinVectors e0 ref
    have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join e0 ref ei ri
      (fun i j=>Fin.cases (bN i) (fun j=>aN j.succ i) j)
    let mov : Nat→Fin (n+3)→Fin (n+4)→R := fun t=>AwgnFieldProjection.joinVectors (W' t) ref
    have ML i j : RealConverges (fun t=>mov t i j) (Head i j) := by
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i
      · simpa only [mov,Head,AwgnFieldProjection.joinVectors,Fin.addCases_left] using wL i j
      · simpa only [mov,Head,AwgnFieldProjection.joinVectors,Fin.addCases_right] using (limit_const (ref i j))
    have ort t i : dot (mov t i) (P t)=0 := by
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i
      · simpa only [mov,AwgnFieldProjection.joinVectors,Fin.addCases_left] using
          orthogonal_residual_spec (W' t) (Wi (η t)) (U t) i
      · simp only [mov,AwgnFieldProjection.joinVectors,Fin.addCases_right]
        change dot (ref i) (P t)=0
        unfold P U
        rw [coord t,yr]
        simpa only [ref,W',η,χ,ψ,zReindex] using zero t i
    have zn i j : dot (Head j) (f i)=0 := by
      refine Fin.addCases (fun j=>?_) (fun j=>?_) j
      · simpa only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_left] using (fN i) j
      · rw [show Head (Fin.natAdd n j)=ref j by simp only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_right]]
        exact Fin.cases (fB i) (fun j=>fA i j.succ) j
    obtain ⟨ζ,ζs,out⟩ := merged_one_line_tail_dispatch Head Hi U P (fun t i=>Z' t (F i)) Qr
      mov ort ML K f fL QL zn UF
    have Ed : TargetMacroLimitEdges k (fun t=>U (ζ t)) (fun t i=>Z' (ζ t) (F i)) := by
      rcases out with h|⟨E,Ct,D,N,sc,ls,ss⟩
      · exact h
      · exact finite_selector_lift_target _ _ E Ct D N sc ls ss
    let final := fun t=>χ (ζ t)
    have fs : StrictSteps final := fun t=>
      Nat.lt_of_lt_of_le (χs (ζ t)) (AwgnBisection.strict_steps_mono χ χs _ _ (ζs t))
    refine ⟨final,fs,target_macro_limit_edges_energy C hfull reg ho (fun t=>X (final t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) final fs) (fun t=>T (final t))
      src F mem fm r ret rf (fun t=>wt (ζ t)) (fun t=>wt0 (ζ t)) (fun t=>wm (ζ t)) φ φ0 φ1 Ed⟩

theorem eighth_actual_triangle_singleton_lower {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 3→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ j,B≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i,F i≠B)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0)
    (rb : r B=0) (rf : ∀ i,r (F i)=i.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0) (fp : ∀ i,0<ω (F i))
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>val (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>val (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>val (A i.succ)))
    (AB : ∀ i,dot (val (A i)) (val B)=0)
    (covers : ∀ D∈centroidBlocks C,(∀ i,D≠A i)→D≠B→∃ i,D=F i)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro δ ds
  have DL (Y : Nat→R) (x : R) (h : RealConverges Y x) := limit_along_strict_steps Y x h δ ds
  obtain ⟨σ,_,H⟩ := eighth_actual_triangle_singleton_subsequence C hfull reg ho (fun t=>X (δ t)) (fun i j=>DL _ _ (hX i j))
    (fun t=>T (δ t)) A B F Bd Fd FB am bm fm r ra rb rf rank K hk0 (fun t=>ht (δ t))
    (divergence_along_strict_steps _ hT δ ds) (fun t=>cap (δ t)) (fun t=>w (δ t)) ω val f
    (fun t=>w0 (δ t)) (fun D dg=>DL _ _ (wl D dg)) (fun D dg j=>DL _ _ (vl D dg j)) mass az bz fp
    l lp lm lz aff tind AB covers (fun i j=>DL _ _ (hvF i j)) φ φ0 φ1
  exact ⟨σ,H⟩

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
