import AWGNEighthPhysicalTwoPairNormalized
import AWGNDualPairConvexProbeBalance
import AWGNPhysicalDualReceiverRelativeUnordered
import AWGNRescaledProjectionLimits
import AWGNPhysicalDualReceiverInterface
import AWGNTwoMacroLineEnergy
import AWGNPhysicalTwoPairBalancedRoutes
import AWGNDualFiniteReceiverBounds
import AWGNFourInteriorRawScoreEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4600000 in
theorem eighth_actual_two_opposite_pairs_subsequence {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (Fi : ∀ i j,F i=F j→i=j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rf : ∀ i,r (F i)=i.succ.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (covers : ∀ D∈centroidBlocks C,(∀ i,D≠A i)→(∀ i,D≠B i)→∃ i,D=F i)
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
  obtain ⟨σ,σs,α,β,α0,β0,α1,β1,out⟩ := eighth_physical_two_pairs_normalized_routes W e0 Wi
    (fun i j=>JL _ _ (e0l i j)) o A (fun t=>z (τ t)) (fun D=>D∈centroidBlocks C) om am (fun t=>s (τ t))
    K H Q Sa Ga (fun t=>s0 (τ t)) H0 Qp (le_of_lt Sa0) (le_of_lt Ga0) (fun t=>w (τ t)) ω val
    (fun t=>w0 (τ t)) (fun D dg=>JL _ _ (wl D dg)) (fun D dg j=>JL _ _ (vl D dg j)) mass az oppA
    B bm Bd bz oppB cA cB ca cb relA relB AB F f fm fp Fd FB Fi (fun i j=>JL _ _ (hvF i j))
    frame.2.2.2.2.2.2.2.2.2.1 frame.2.2.2.2.2.2.2.2.2.2.1 zsh gc xc sm sharpW sharpD ct
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (σs t) J0
  let Y := fun t=>X (ψ t)
  let S := fun t=>T (ψ t)
  have YL i j := limit_along_strict_steps _ _ (hX i j) ψ ψs
  let fold : Fin (k+2)→Fin (k+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
  let rt := fun x=>fold (r x)
  have rA i : rt (A i)=0 := by unfold rt;rw [ra];rfl
  have rB i : rt (B i)=0 := by unfold rt;rw [rb];rfl
  have rF i : rt (F i)=i.succ := by unfold rt;rw [rf];rfl
  rcases out with edges|ea|eb|ec|out
  · refine ⟨ψ,ψs,?_⟩
    let src : Fin (k+2)→Fin 2→CentroidBlock m := Fin.cases A (Fin.cases B (fun i _=>F i))
    let wt : Nat→Fin (k+2)→Fin 2→R := fun t=>Fin.cases (α t) (Fin.cases (β t) (fun _=>Fin.cases 1 (fun _=>0)))
    have ret (i : Fin (k+2)) j : r (src i j)=i := Fin.cases (ra j) (fun i=>Fin.cases (rb j) (fun i=>rf i) i) i
    have mem i j : src i j∈centroidBlocks C := Fin.cases (am j) (fun i=>Fin.cases (bm j) (fun i=>fm i) i) i
    have w0' t i j : 0≤wt t i j := Fin.cases (α0 t j) (fun i=>Fin.cases (β0 t j)
      (fun _=>Fin.cases (show (0:R)≤1 by grind only) (fun _=>AwgnFieldToolkit.le_refl) j) i) i
    have w1' t i : finSum (wt t i)=1 := by
      refine Fin.cases (α1 t) (fun i=>?_) i
      refine Fin.cases (β1 t) (fun _=>?_) i
      change finSum (Fin.cases (1:R) (fun _ : Fin 1=>0))=1
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)+(0+0)=1
      rw [AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero]
    let U := fun t=>coordinates (fun i=>z (ψ t) (A i)) (α t)
    let V := fun t=>coordinates (fun i=>z (ψ t) (B i)) (β t)
    let M : Nat→Fin (k+2)→Fin (n+4)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>z (ψ t) (F i)))
    have eq t i : coordinates (fun j=>centroidCodeScaled Y S t (src i j)) (wt t i)=M t i := by
      refine Fin.cases rfl (fun i=>?_) i
      refine Fin.cases rfl (fun i=>?_) i
      funext l
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)*z (ψ t) (F i) l+(0*z (ψ t) (F i) l+0)=z (ψ t) (F i) l
      grind only
    exact target_dot_edges_physical_energy (by decide : 0<2) C hfull reg ho Y YL S src r ret mem wt w0' w1'
      φ φ0 φ1 (by simpa only [eq] using edges)
  · exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho Y YL S A F am fm rt rA rF α α0 α1 φ φ0 φ1 ea⟩
  · exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho Y YL S B F bm fm rt rB rF β β0 β1 φ φ0 φ1 eb⟩
  · obtain ⟨E,Ct,D,N,sc,ls,ss⟩ := ec
    have ed := finite_selector_lift_target (fun t=>coordinates (fun i=>z (ψ t) (A i)) (α t))
      (fun t i=>z (ψ t) (F i)) E Ct D N sc ls ss
    exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho Y YL S A F am fm rt rA rF α α0 α1 φ φ0 φ1 ed⟩
  · obtain ⟨fnorm,wa,wb,wap,wbp,wal,wbl,x,a,b,xp,ab,xn,en,fn,eX,fX,xF,PA,PB,_UV,D,
      ⟨LA,_LA0,LAi,LAL⟩,⟨LB,_LB0,LBi,LBL⟩⟩ := out
    let eA := val (A 0)
    let eB := val (B 0)
    have ep : 0<dot eA eA := centroid_heavy_self_positive _
      (by have J:=mass (A 0) (am 0);rwa [az,AwgnFieldToolkit.zero_add] at J)
    have fp' : 0<dot eB eB := centroid_heavy_self_positive _
      (by have J:=mass (B 0) (bm 0);rwa [bz,AwgnFieldToolkit.zero_add] at J)
    obtain ⟨J,Θ,Γ,lam,mu,massMix,ratio,sums,cmpA,cmpB,bal⟩ := dual_pair_convex_fixed_probe_balance
      (fun t=>W (σ t)) (fun t=>Wi (σ t))
      (fun t j=>z (ψ t) (A j)) (fun t j=>z (ψ t) (B j))
      (fun t=>s (ψ t)) α β α1 β1 wa wb wap wbp eA eB x a b ep fp' xp ab AB eX fX PA PB
    let η := fun t=>σ (t+J)
    let χ := fun t=>ψ (t+J)
    have χs : StrictSteps χ := by
      intro t
      change ψ (t+J)<ψ (t+1+J)
      have E : t+1+J=t+J+1 := by omega
      rw [E]
      exact ψs (t+J)
    let Y' := fun t=>X (χ t)
    let T' := fun t=>T (χ t)
    let z' := centroidCodeScaled Y' T'
    have zReindex t D : z' t D=z (χ t) D := by rfl
    let W' := fun t=>W (η t)
    let s' := fun t=>s (χ t)
    let α' := fun t=>α (t+J)
    let β' := fun t=>β (t+J)
    let LA' := fun t=>LA (t+J)
    let LB' := fun t=>LB (t+J)
    have χL (Y : Nat→R) (x : R) (h : RealConverges Y x) := limit_along_strict_steps Y x h χ χs
    have shift (Y : Nat→R) (x : R) (h : RealConverges Y x) := convergence_after_common_tail Y x h J
    have ηL (Y : Nat→R) (x : R) (h : RealConverges Y x) :=
      shift _ _ (limit_along_strict_steps Y x h σ σs)
    have fL i j : RealConverges (fun t=>z' t (F i) j) (f i j) := χL _ _ (hvF i j)
    obtain ⟨Fmax,Fp,Fbound⟩ := finite_receiver_profiles_have_uniform_bound z' F f fL
    have qP : 0< -(a/b) := by
      have bn : b≠0 := fun h=>by rw [h,AwgnFieldToolkit.mul_zero] at ab;grind only
      have abp : 0< -(a*b) := by grind only
      have bb : 0<b*b := by
        by_cases bp : 0<b
        · exact AwgnFieldToolkit.mul_pos bp bp
        · have hb : 0< -b := by grind only
          have J := AwgnFieldToolkit.mul_pos hb hb
          grind only
      have H := AwgnFieldToolkit.mul_pos abp (inverse_positive_of_positive _ bb)
      have E := AwgnFieldToolkit.div_mul_cancel (a:=1) bn
      grind only
    have gP : 0< -(dot x x*a*b) := by
      have H := AwgnFieldToolkit.mul_pos xp (show 0< -(a*b) by grind only)
      grind only
    have hP : 0<H := AwgnFieldToolkit.mul_pos Ga0 (by grind only)
    let src : Fin (2+2)→CentroidBlock m := Fin.addCases A B
    let wt : Nat→Fin (2+2)→R := fun t=>Fin.addCases (Θ t) (Γ t)
    have wm t : finSum (Θ t)+finSum (Γ t)=1 := by rw [(sums t).1,(sums t).2];exact (massMix t).2.2
    have wt1 t : finSum (wt t)=1 := by
      rw [AwgnFieldProjection.finSum_partition]
      simpa only [wt,Fin.addCases_left,Fin.addCases_right] using wm t
    have coords t : coordinates (fun i=>z' t (src i)) (wt t)=
        (fun j=>coordinates (fun i=>z' t (A i)) (Θ t) j+coordinates (fun i=>z' t (B i)) (Γ t) j) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition]
      simp only [src,wt,Fin.addCases_left,Fin.addCases_right]
    let U := fun t=>coordinates (fun j=>z' t (src j)) (wt t)
    let P := fun t=>orthogonalResidual (W' t) (Wi (η t)) (U t)
    let Qr := fun t i=>orthogonalResidual (W' t) (Wi (η t)) (z' t (F i))
    have UF i : RelativeScoreTail (fun t=>dot (U t) (z' t (F i))) (fun t=>dot (P t) (Qr t i)) K := by
      have wL j l : RealConverges (fun t=>W' t j l) (e0 j l) := ηL _ _ (JL _ _ (e0l j l))
      obtain ⟨M,Mp,Mbound⟩ := moving_owner_finite_receiver_uniform_dot W' e0
        (fun t=>z' t (F i)) (f i) wL (fL i)
      have H := physical_dual_balanced_receiver_relative_tail_unordered W' (fun t=>Wi (η t)) z' o
        A B (F i) (fun D=>D∈centroidBlocks C) om am bm (fm i)
        (fun i j=>Ne.symm (Bd j i)) (fun j=>Ne.symm (Fd i j)) (fun j=>Ne.symm (FB i j))
        α' Θ β' Γ s' (fun t=>wa (t+J)) (fun t=>wb (t+J)) lam mu LA' LB'
        K Sa H Q Ga Fmax M (-(a/b)) (-(dot x x*a*b))
        (le_of_lt Sa0) hP Q0 (le_of_lt Ga0) Fp (le_of_lt Mp) qP gP
        (fun t=>inverse_positive_of_positive _ (ht (χ t))) (fun t=>wap (t+J)) (fun t=>wbp (t+J))
        (fun t=>(massMix t).1) (fun t=>(massMix t).2.1) (fun t=>(massMix t).2.2)
        (source_profile_majorant_strict 0 z' A α' LA' (fun t=>α0 (t+J) 0) (fun t=>LAi (t+J) 0))
        (source_profile_majorant_strict 0 z' B β' LB' (fun t=>β0 (t+J) 0) (fun t=>LBi (t+J) 0))
        (fun t j=>PA.1 (t+J) j) (fun t j=>PB.1 (t+J) j)
        (fun t=>α1 (t+J)) (fun t=>β1 (t+J)) (fun t j=>le_of_lt (cmpA t j).1) (fun t j=>le_of_lt (cmpB t j).1) wm
        (fun t j=>⟨(cmpA t j).2.1,by have H:=(cmpA t j).2.2;grind only⟩)
        (fun t j=>⟨(cmpB t j).2.1,by have H:=(cmpB t j).2.2;grind only⟩)
        (χL _ _ sl) (shift _ _ wal) (shift _ _ wbl)
        (fun j=>shift _ _ (PA.2.2.2.1 j)) (fun j=>shift _ _ (PB.2.2.2.1 j)) ratio
        (shift _ _ D) (fun j jg=>ηL _ _ (zsh j jg)) (shift _ _ LAL) (shift _ _ LBL)
        (shift _ _ PA.2.2.1) (shift _ _ PB.2.2.1)
        (fun t j=>LAi (t+J) j) (fun t j=>LBi (t+J) j)
        (fun t j fa fb=>by obtain ⟨l,lE⟩:=covers (o j) (om j) fa fb;rw [lE];exact Fbound t l)
        (fun t=>Fbound t i) Mbound
        (fun t=>gc (η t)) (fun t=>xc (η t)) (fun t=>sm (η t))
        (fun t=>sharpW (η t)) (fun t=>sharpD (η t)) (fun t=>ct (η t))
      simpa only [U,P,Qr,coords,dot_add_left_real] using H
    have rat i : rt (src i)=0 := Fin.addCases
      (fun i=>by simpa only [src,Fin.addCases_left] using rA i)
      (fun i=>by simpa only [src,Fin.addCases_right] using rB i) i
    have mem i : src i∈centroidBlocks C := Fin.addCases
      (fun i=>by simpa only [src,Fin.addCases_left] using am i)
      (fun i=>by simpa only [src,Fin.addCases_right] using bm i) i
    have wt0 t i : 0≤wt t i :=
      Fin.addCases
        (fun i=>by simpa only [wt,Fin.addCases_left] using le_of_lt (cmpA t i).1)
        (fun i=>by simpa only [wt,Fin.addCases_right] using le_of_lt (cmpB t i).1) i
    have wL j l : RealConverges (fun t=>W' t j l) (e0 j l) := ηL _ _ (JL _ _ (e0l j l))
    obtain ⟨eu,eo⟩ := physical_owner_orthonormal_limit W' e0 wL
      (fun t i=>centroidRawProfile (z' t (o i))) s' H
      (fun i=>ηL _ _ (zsh (o i) (om i))) (fun t i j=>by
        have D := gc (η t) i j
        let a := centroidRawProfile (z' t (o i))
        let b := centroidRawProfile (z' t (o j))
        have E : H*(s' t*a)*(s' t*b)=(H*(s' t*s' t))*a*b := by grind only
        change realAbs (axisDefect (W' t) i j)≤H*(s' t*a)*(s' t*b)
        rw [E]
        exact D)
    have ei : CoordinateIndependent e0 := AwgnFieldProjection.orthogonal_independent e0
      (fun i=>by rw [eu];grind only) eo
    have QL i := limit_orthogonal_residual_at_normal W' e0 (fun t=>z' t (F i)) (f i)
      wL (fL i) (fun t=>Wi (η t)) ei (fnorm i).2.2
    let ref : Fin 3→Fin (n+4)→R := Fin.cases eA (Fin.cases eB (fun _ : Fin 1=>x))
    have ri : CoordinateIndependent ref := by
      apply AwgnFieldProjection.orthogonal_independent
      · intro i
        exact Fin.cases (show dot eA eA≠0 by grind only) (fun i=>Fin.cases (show dot eB eB≠0 by grind only)
          (fun _=>show dot x x≠0 by grind only) i) i
      · intro i j
        refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i
        · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j=>Fin.cases (fun _=>AB) (fun _ _=>eX) j) j
        · refine Fin.cases (fun _=>(dot_comm _ _).trans AB)
            (fun j=>Fin.cases (fun N=>False.elim (N rfl)) (fun _ _=>fX) j) j
        · refine Fin.cases (fun _=>(dot_comm _ _).trans eX)
            (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans fX)
              (fun j N=>False.elim (N (congrArg (fun k : Fin 1=>k.succ.succ) (Subsingleton.elim i j)))) j) j
    let Head : Fin (n+3)→Fin (n+4)→R := AwgnFieldProjection.joinVectors e0 ref
    have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join e0 ref ei ri
      (fun i j=>Fin.cases (en i) (fun j=>Fin.cases (fn i) (fun _=>xn i) j) j)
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
        rw [coords t]
        simpa only [ref,W',η,χ,ψ,zReindex] using bal t i
    have zn i j : dot (Head j) (f i)=0 := by
      refine Fin.addCases (fun j=>?_) (fun j=>?_) j
      · simpa only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_left] using (fnorm i).2.2 j
      · rw [show Head (Fin.natAdd n j)=ref j by simp only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_right]]
        exact Fin.cases (fnorm i).1 (fun j=>Fin.cases (fnorm i).2.1 (fun _=>xF i) j) j
    obtain ⟨ζ,ζs,out⟩ := merged_one_line_tail_dispatch Head Hi U P (fun t i=>z' t (F i)) Qr
      mov ort ML K f fL QL zn UF
    have Ed : TargetMacroLimitEdges k (fun t=>U (ζ t)) (fun t i=>z' (ζ t) (F i)) := by
      rcases out with h|⟨E,Ct,D,N,sc,ls,ss⟩
      · exact h
      · exact finite_selector_lift_target _ _ E Ct D N sc ls ss
    let final := fun t=>χ (ζ t)
    have fs : StrictSteps final := fun t=>
      Nat.lt_of_lt_of_le (χs (ζ t)) (AwgnBisection.strict_steps_mono χ χs _ _ (ζs t))
    refine ⟨final,fs,target_macro_limit_edges_energy C hfull reg ho (fun t=>X (final t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) final fs) (fun t=>T (final t))
      src F mem fm rt rat rF (fun t=>wt (ζ t)) (fun t=>wt0 (ζ t)) (fun t=>wt1 (ζ t)) φ φ0 φ1 Ed⟩

theorem eighth_actual_two_opposite_pairs_lower {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (Fi : ∀ i j,F i=F j→i=j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rf : ∀ i,r (F i)=i.succ.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (covers : ∀ D∈centroidBlocks C,(∀ i,D≠A i)→(∀ i,D≠B i)→∃ i,D=F i)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro δ ds
  have DL (Y : Nat→R) (x : R) (h : RealConverges Y x) := limit_along_strict_steps Y x h δ ds
  obtain ⟨σ,_,H⟩ := eighth_actual_two_opposite_pairs_subsequence C hfull reg ho (fun t=>X (δ t)) (fun i j=>DL _ _ (hX i j))
    (fun t=>T (δ t)) A B F Bd Fd FB Fi am bm fm r ra rb rf rank K hk0 (fun t=>ht (δ t))
    (divergence_along_strict_steps _ hT δ ds) (fun t=>cap (δ t)) (fun t=>w (δ t)) ω val f
    (fun t=>w0 (δ t)) (fun D dg=>DL _ _ (wl D dg)) (fun D dg j=>DL _ _ (vl D dg j)) mass az bz fp oppA oppB
    cA cB ca cb relA relB AB covers (fun i j=>DL _ _ (hvF i j)) φ φ0 φ1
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
