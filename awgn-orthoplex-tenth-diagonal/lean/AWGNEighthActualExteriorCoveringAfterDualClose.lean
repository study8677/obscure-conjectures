import AWGNEighthActualExteriorReduceToAntipodal
import AWGNEighthPhysicalTwoPairsExteriorCovering
import AWGNEighthActualExteriorRichAfterDualClose
import AWGNEighthExteriorDualFullClose
import AWGNEighthExteriorBoundedRoutesEnergy
import AWGNEighthActualTwoPairLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def EighthActualExteriorCoveringPostDualPacket {m n k : Nat}
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (D₀ : CentroidBlock m)
    (v : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (o : Fin n→CentroidBlock m) (s : Nat→R) (K : R) : Prop :=
    ∃ (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
      (H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
      (α β : Nat→Fin 2→R) (w u : Nat→R) (p q : Fin (n+4)→R) (L M : R),
      let hW := frame.2.2.2.2.2.2.2.1
      (∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) ∧
      (∀ t i,0≤α t i) ∧ (∀ t i,0≤β t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,finSum (β t)=1) ∧
      (∀ t,0<w t) ∧ (∀ t,0<u t) ∧ RealConverges w L ∧ RealConverges u M ∧
      (∀ i,dot (W0 i) p=0) ∧ (∀ i,dot (W0 i) q=0) ∧ (∀ i,dot (W0 i) (v D₀)=0) ∧
      (L=0→normalizedPhysicalPairPacket W hW (fun t i=>Z t (A i)) s α w (v (A 0)) p) ∧
      (M=0→normalizedPhysicalPairPacket W hW (fun t i=>Z t (B i)) s β u (v (B 0)) q) ∧
      EighthPhysicalExteriorRates W hW W0 Z s K A B D₀ α β w u v p q L M ∧
      ExteriorTwoPairCoveringProjectedPacket W Z o good A B α β s w u K L M p q ∧
      (L=0→0<dot p p) ∧ (M=0→0<dot q q) ∧
      (∀ i j,dot (W0 j) (f i)=0) ∧
      (∀ i,dot (v (A 0)) (f i)=0 ∧ dot (v (B 0)) (f i)=0) ∧
      (∀ t,0<s t) ∧ RealConverges s 0 ∧
      (∀ E,good E→(∀ i,E≠exteriorSites A B D₀ i)→∃ v : Fin (n+4)→R,∀ j,RealConverges (fun t=>Z t E j) (v j)) ∧
      (∀ D,good D→(∃ i,D=exteriorSites A B D₀ i)→
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))) ∧
      EighthExteriorRichPostDual p q (v D₀) f L M

set_option maxHeartbeats 6600000 in
theorem eighth_actual_two_pairs_exterior_reduce_covering_after_dual_close {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (dA : ∀ j,D≠A j) (dB : ∀ j,D≠B j) (dF : ∀ i,F i≠D)
    (Fi : ∀ i j,F i=F j→i=j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (dm : D∈centroidBlocks C) (inj : ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rd : r D=0) (rf : ∀ i,r (F i)=i.succ.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (dz : ω D=0) (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (covers : ∀ E∈centroidBlocks C,(∀ i,E≠exteriorSites A B D i)→∃ i,E=F i)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
      (∃ o : Fin n→CentroidBlock m,
        EighthActualExteriorCoveringPostDualPacket (fun t=>centroidCodeScaled X T (σ t)) (fun D=>D∈centroidBlocks C)
        A B D val f o (fun t=>(1:R)/T (σ t)) K)) := by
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
  obtain ⟨σ,σs,α,β,α0,β0,α1,β1,out⟩ := eighth_physical_two_pairs_exterior_dispatch_covering W e0 Wi
    (fun i j=>JL _ _ (e0l i j)) o A (fun t=>z (τ t)) (fun D=>D∈centroidBlocks C) om am (fun t=>s (τ t))
    K H Q Sa Ga (fun t=>s0 (τ t)) H0 Qp (le_of_lt Sa0) (le_of_lt Ga0) (fun t=>w (τ t)) ω val
    (fun t=>w0 (τ t)) (fun D dg=>JL _ _ (wl D dg)) (fun D dg j=>JL _ _ (vl D dg j)) mass az oppA
    D dm dz dA B bm Bd dB bz oppB cA cB ca cb relA relB AB F f fm fp Fd FB Fi dF (fun i j=>JL _ _ (hvF i j))
    (fun t=>frame.2.2.2.2.2.2.2.2.2.1 t) (fun t=>frame.2.2.2.2.2.2.2.2.2.2.1 t) zsh gc xc sm sharpW sharpD ct
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (σs t) J0
  let Y := fun t=>X (ψ t)
  let S := fun t=>T (ψ t)
  let M := fun t=>W (σ t)
  let s' := fun t=>s (ψ t)
  have ψL (U : Nat→R) (x : R) (h : RealConverges U x) := limit_along_strict_steps U x h ψ ψs
  have σL (U : Nat→R) (x : R) (h : RealConverges U x) := limit_along_strict_steps U x h σ σs
  have YL i j := ψL _ _ (hX i j)
  have WL i j := σL _ _ (JL _ _ (e0l i j))
  have f' i j := ψL _ _ (hvF i j)
  have sw : PhysicalMixedFrameTail (centroidCodeScaled Y S) M o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga :=
    ⟨fun D dg=>σL _ _ (zsh D dg),fun t=>s0 _,H0,Q0,le_of_lt Sa0,le_of_lt Ga0,om,fun t=>Wi _,
      ⟨e0,WL⟩,fun t=>frame.2.2.2.2.2.2.2.2.2.1 (σ t),fun t=>frame.2.2.2.2.2.2.2.2.2.2.1 (σ t),
      fun t=>gc (σ t),fun t=>xc (σ t),fun t=>sm (σ t),fun t=>sharpW (σ t),fun t=>sharpD (σ t),fun t=>ct (σ t)⟩
  have bounded := eighth_exterior_bounded_edge_routes_energy C hfull reg ho Y YL S A B F am bm fm r ra rb rf
    α β α0 β0 α1 β1 φ φ0 φ1
  rcases out with h|h|h|⟨LA,LB,p,q,wa,wb,wap,wbp,waL,wbL,pn,qn,dn,PA,PB,rates,pPositive,qPositive,fNorm,fAB,polar,rich,residual⟩
  · exact ⟨ψ,ψs,Or.inl (bounded (Or.inl h))⟩
  · exact ⟨ψ,ψs,Or.inl (bounded (Or.inr (Or.inl h)))⟩
  · exact ⟨ψ,ψs,Or.inl (bounded (Or.inr (Or.inr h)))⟩
  · have finiteProfiles (E : CentroidBlock m) (Eg : E∈centroidBlocks C) (ne : ∀ i,E≠exteriorSites A B D i) :
        ∃ l : Fin (n+4)→R,∀ j,RealConverges (fun t=>z (ψ t) E j) (l j) := by
      obtain ⟨i,rfl⟩ := covers E Eg ne
      exact ⟨f i,f' i⟩
    have heavyProfiles (E : CentroidBlock m) (Eg : E∈centroidBlocks C) (he : ∃ i,E=exteriorSites A B D i) :
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>z (ψ t) E) 0) 0 ∧
        ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>z (ψ t) E) 0*z (ψ t) E j) (val E j) := by
      have zero : ω E=0 := by
        obtain ⟨i,rfl⟩ := he
        exact exterior_sites_cases (fun i=>ω (exteriorSites A B D i)=0) (fun i=>by simpa only [exteriorSites_A] using az i)
          (fun i=>by simpa only [exteriorSites_B] using bz i) (by simpa only [exteriorSites_D] using dz) i
      have H := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>z t E) (fun t=>w t E) 0 (ω E) (val E)
        (fun t=>w0 t E) (wl E Eg) (vl E Eg) (mass E Eg)
      rw [zero] at H
      exact ⟨ψL _ _ H.1,fun j=>ψL _ _ (H.2 j)⟩
    have residual_packet (h : EighthExteriorRichPostDual p q (val D) f LA LB) :
      EighthActualExteriorCoveringPostDualPacket (fun t=>centroidCodeScaled X T (ψ t)) (fun D=>D∈centroidBlocks C)
        A B D val f o s' K :=
      ⟨M,e0,H,Q,Sa,Ga,sw,α,β,wa,wb,p,q,LA,LB,WL,α0,β0,α1,β1,wap,wbp,waL,wbL,pn,qn,dn,PA,PB,rates,rich,pPositive,qPositive,fNorm,fAB,
        (fun t=>inverse_positive_of_positive _ (ht (ψ t))),ψL _ _ sl,finiteProfiles,heavyProfiles,h⟩
    rcases residual.cases with h|h|⟨za,zb,h|h|h|⟨c,d,cp,dp,ant,ind,Fz⟩⟩
    · exact ⟨ψ,ψs,Or.inr ⟨o,residual_packet (Or.inl h)⟩⟩
    · exact ⟨ψ,ψs,Or.inr ⟨o,residual_packet (Or.inr (Or.inl h))⟩⟩
    · have fps i : ∀ j,F i≠exteriorSites A B D j := by
        refine exterior_sites_cases (fun j=>F i≠exteriorSites A B D j) ?_ ?_ ?_
        · intro j;simpa only [exteriorSites_A] using Fd i j
        · intro j;simpa only [exteriorSites_B] using FB i j
        · simpa only [exteriorSites_D] using dF i
      have cov i (a : ∀ j,o i≠A j) (b : ∀ j,o i≠B j) (d : o i≠D) : ∃ j,o i=F j := by
        apply covers _ (om i)
        refine exterior_sites_cases _ ?_ ?_ ?_
        · intro j;simpa only [exteriorSites_A] using a j
        · intro j;simpa only [exteriorSites_B] using b j
        · simpa only [exteriorSites_D] using d
      let d := fun t=>compactSiteWeight (fun _ : Fin 1=>z (ψ t) D) 0
      have invL :=
        inverse_profile_preserves_limits (fun t (_ : Fin 1)=>z t D) (fun t=>w t D) 0 (ω D) (val D)
          (fun t=>w0 t D) (wl D dm) (vl D dm) (mass D dm)
      have dzL : RealConverges d 0 := by
        have h := ψL _ _ invL.1
        rwa [dz] at h
      have dVL j : RealConverges (fun t=>d t*z (ψ t) D j) (val D j) := ψL _ _ (invL.2 j)
      have dpos : 0<dot (val D) (val D) := centroid_heavy_self_positive _
        (by simpa only [dz,AwgnFieldToolkit.zero_add] using mass D dm)
      obtain ⟨c,cp,opp⟩ := antipodal_positive_pair_ratio p q h
      have clear (x : Fin (n+4)→R) (p0 : dot p x≤0) (q0 : dot q x≤0) : dot q x=0 := by
        have E : p=(fun j=>(-c)*q j) := by funext j;rw [opp];grind only
        rw [E,dot_scale_left_real] at p0
        by_cases H : dot q x=0
        · exact H
        · have J := AwgnFieldToolkit.mul_pos cp (show 0< -(dot q x) by grind only)
          grind only
      have pd := polar za zb
      have vd := rates.orthLimits (val D) (Or.inr (Or.inr rfl))
      have yq : dot q (val D)=0 := clear _ pd.1 pd.2.1
      have fq i : dot q (f i)=0 := clear _ (pd.2.2 i).1 (pd.2.2 i).2
      have r0 : EighthPhysicalExteriorRates M (fun t=>Wi (σ t)) e0
          (centroidCodeScaled Y S) s' K A B D α β wa wb val p q 0 0 := by
        have raw : EighthPhysicalExteriorRates M (fun t=>Wi (σ t)) e0
            (centroidCodeScaled Y S) s' K A B D α β wa wb val p q LA LB := rates
        rw [za,zb] at raw
        exact raw
      obtain ⟨ξ,xis,θ,θ0,θm,lower⟩ :=
        eighth_exterior_antipodal_dual_full_close M e0 WL (centroidCodeScaled Y S) o
          (fun E=>E∈centroidBlocks C) A B D F f inj fm fps am bm dm (fun i j=>Ne.symm (Bd j i))
          (fun i=>Ne.symm (dA i)) (fun i=>Ne.symm (dB i)) cov f'
          s' wa wb K H Q Sa Ga hk0 sw α β (fun t=>inverse_positive_of_positive _ (ht (ψ t)))
          (ψL _ _ sl) α1 β1 wap wbp (by simpa only [za] using waL) (by simpa only [zb] using wbL)
          val p q (qPositive zb) AB qn dn fNorm vd.1 vd.2 yq
          (fun i=>(fAB i).1) (fun i=>(fAB i).2) fq dpos h (PA za) (PB zb) r0 ⟨dzL,dVL⟩
      let χ := fun t=>ψ (ξ t)
      have hsχ : StrictSteps χ := fun t=>
        Nat.lt_of_lt_of_le (ψs (ξ t)) (AwgnBisection.strict_steps_mono ψ ψs _ _ (xis t))
      let src := exteriorSites A B D
      let fold : Fin (k+2)→Fin (k+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
      let rt := fun x=>fold (r x)
      have rA i : rt (A i)=0 := by unfold rt;rw [ra];rfl
      have rB i : rt (B i)=0 := by unfold rt;rw [rb];rfl
      have rD : rt D=0 := by unfold rt;rw [rd];rfl
      have rF i : rt (F i)=i.succ := by unfold rt;rw [rf];rfl
      have mem : ∀ i,src i∈centroidBlocks C := by
        refine exterior_sites_cases _ (fun i=>?_) (fun i=>?_) ?_
        · simpa only [src,exteriorSites_A] using am i
        · simpa only [src,exteriorSites_B] using bm i
        · simpa only [src,exteriorSites_D] using dm
      have rS : ∀ i,rt (src i)=0 := by
        refine exterior_sites_cases _ (fun i=>?_) (fun i=>?_) ?_
        · simpa only [src,exteriorSites_A] using rA i
        · simpa only [src,exteriorSites_B] using rB i
        · simpa only [src,exteriorSites_D] using rD
      have ed : TargetMacroLimitEdges (k+1) (fun t=>coordinates (fun i=>z (χ t) (src i)) (θ t))
            (fun t i=>z (χ t) (F i)) := by
        have E : HasTargetDotEdges (k+1) (fun t=>Fin.cases (coordinates (fun i=>z (χ t) (src i)) (θ t))
                (fun i=>z (χ t) (F i))) := by
          have Zχ t E : centroidCodeScaled Y S (ξ t) E=z (χ t) E := rfl
          simpa only [Zχ,src] using lower
        exact E
      exact ⟨χ,hsχ,Or.inl (target_macro_limit_edges_energy C hfull reg ho
        (fun t=>X (χ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) χ hsχ) (fun t=>T (χ t))
        src F mem fm rt rS rF θ θ0 θm φ φ0 φ1 ed)⟩
    · exact ⟨ψ,ψs,Or.inr ⟨o,residual_packet (Or.inr (Or.inr ⟨za,zb,Or.inl h⟩))⟩⟩
    · exact ⟨ψ,ψs,Or.inr ⟨o,residual_packet (Or.inr (Or.inr ⟨za,zb,Or.inr h⟩))⟩⟩
    · have fps i : ∀ j,F i≠exteriorSites A B D j := by
        refine exterior_sites_cases (fun j=>F i≠exteriorSites A B D j) ?_ ?_ ?_
        · intro j;simpa only [exteriorSites_A] using Fd i j
        · intro j;simpa only [exteriorSites_B] using FB i j
        · simpa only [exteriorSites_D] using dF i
      let fold : Fin (k+2)→Fin (k+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
      let rt := fun x=>fold (r x)
      have rA i : rt (A i)=0 := by unfold rt;rw [ra];rfl
      have rB i : rt (B i)=0 := by unfold rt;rw [rb];rfl
      have rD : rt D=0 := by unfold rt;rw [rd];rfl
      have rF i : rt (F i)=i.succ := by unfold rt;rw [rf];rfl
      have invL D (dg : D∈centroidBlocks C) :=
        inverse_profile_preserves_limits (fun t (_ : Fin 1)=>z t D) (fun t=>w t D) 0 (ω D) (val D)
          (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
      have dzL : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>z (ψ t) D) 0) 0 := by
        have h := ψL _ _ (invL D dm).1
        rwa [dz] at h
      rw [za,zb] at rates
      obtain ⟨κ,κs,lo⟩ := eighth_exterior_strict_interior_actual_energy C hfull reg ho Y S YL M e0 WL o
        (fun D=>D∈centroidBlocks C) (fun _ h=>h) s' K H Q Sa Ga
        (fun t=>inverse_positive_of_positive _ (ht (ψ t))) (ψL _ _ sl) sw
        A B D am bm dm inj F f fm fps (fun i h=>covers _ (om i) h) f' α β wa wb α1 β1 wap wbp
        (by simpa only [za] using waL) (by simpa only [zb] using wbL) val p q qn dn AB cA cB ca cb relA relB
        c d cp dp ant ind rt rA rB rD rF φ φ0 φ1 Fz dzL rates (PA za) (PB zb)
      let χ := fun t=>ψ (κ t)
      have χs : StrictSteps χ := fun t=>
        Nat.lt_of_lt_of_le (ψs (κ t)) (AwgnBisection.strict_steps_mono ψ ψs _ _ (κs t))
      exact ⟨χ,χs,Or.inl lo⟩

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
