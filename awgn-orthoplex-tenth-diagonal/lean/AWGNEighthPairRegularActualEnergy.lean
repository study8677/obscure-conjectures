import AWGNPhysicalMixedFrameLimitGeometry
import AWGNEighthActualPairTriangle
import AWGNTargetMacroLimitEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11900000 in
theorem eighth_actual_pair_regular_energy_subsequence {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (Bd : ∀ j i,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (inj : Function.Injective (pairRegularSites A B))
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin (k+1)→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (_fp : ∀ i,0<ω (F i))
    (opp : dot (val (A 1)) (val (A 0))<0)
    (cA : R) (cAp : 0<cA) (oppA : ∀ j,val (A 1) j= -(cA*val (A 0) j))
    (Vind : CoordinateIndependent (fun i=>val (B i)))
    (off : ∀ i j,i≠j→dot (val (B i)) (val (B j))≤0)
    (AB : ∀ i,dot (val (A 0)) (val (B i))=0)
    (covers : ∀ D∈centroidBlocks C,(∀ i,D≠pairRegularSites A B i)→∃ i,D=F i)
    (Fi : Function.Injective F)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k+2:Nat):R))*(((k+2:Nat):R))-((k+2:Nat):R))-ε≤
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
  have wN : CoordinateIndependent e0 ∧
      (∀ (D : CentroidBlock m),D∈centroidBlocks C→∀ u : Fin (n+4)→R,∀ z : Nat→R,(∀ t,0≤z t) →
        (∀ t,z t*centroidRawProfile (centroidCodeScaled X T (τ t) D)=1) →
        (∀ j,RealConverges (fun t=>z t*centroidCodeScaled X T (τ t) D j) (u j)) →
        ∀ i,dot (e0 i) u=0) ∧
      (∀ (D : CentroidBlock m),D∈centroidBlocks C→∀ u : Fin (n+4)→R,
        (∀ j,RealConverges (fun t=>centroidCodeScaled X T (τ t) D j) (u j)) →∀ i,dot (e0 i) u=0) :=
    physical_mixed_frame_limit_geometry W e0 (fun i j=>JL _ _ (e0l i j)) (fun t=>z (τ t)) o
      (fun D=>D∈centroidBlocks C) (fun t=>s (τ t)) K H Q Sa Ga frame
  have heavyNormal D (dg : D∈centroidBlocks C) i : dot (e0 i) (val D)=0 :=
    wN.2.1 D dg (val D) (fun t=>inv (τ t) D) (fun t=>le_of_lt (compact_weight_positive _ _))
      (fun t=>compact_weight_profile_mass _ _) (fun j=>JL _ _ ((invL D dg).2 j)) i
  have fn i j : dot (e0 j) (f i)=0 := wN.2.2 _ (fm i) (f i) (fun l=>JL _ _ (hvF i l)) j
  have polar i j : dot (val (A i)) (f j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>z (τ t) (A i)) (fun t=>z (τ t) (F j))
      (fun t=>w (τ t) (A i)) (val (A i)) (f j) K (fun t=>w0 _ _) (by simpa only [az] using JL _ _ (wl _ (am i)))
      (fun l=>JL _ _ (vl _ (am i) l)) (fun l=>JL _ _ (hvF j l)) (fun t=>ct t _ _ (am i) (fm j) (Ne.symm (Fd j i)))
  have af i : dot (val (A 0)) (f i)=0 := by
    have P := polar 0 i
    have Q := polar 1 i
    have E : val (A 1)=(fun j=>(-cA)*val (A 0) j) := by funext j;rw [oppA];grind only
    rw [E,dot_scale_left_real] at Q
    by_cases eq : dot (val (A 0)) (f i)=0
    · exact eq
    · have h := AwgnFieldToolkit.mul_pos cAp (show 0< -(dot (val (A 0)) (f i)) by grind only)
      grind only
  obtain ⟨σ,σs,θ,pθ,mθ,edge⟩ := eighth_pair_regular_four_normal_target_edges W e0 wN.1 (fun i j=>JL _ _ (e0l i j))
    (fun t=>z (τ t)) o (fun D=>D∈centroidBlocks C) A B F am bm fm inj
    (fun i=>covers _ (om i)) (fun i j=>Bd j i) Fd FB val ω cA cAp oppA (fun t=>s (τ t))
    K H Q Sa Ga (fun t=>inverse_positive_of_positive _ (ht (τ t))) (JL _ _ sl) hk0 Qp frame
    (fun t=>w (τ t)) (fun t=>w0 _) (fun D h=>JL _ _ (wl D h)) (fun D h j=>JL _ _ (vl D h j))
    mass az opp bz Vind off (heavyNormal _ (am 0)) (fun i j=>heavyNormal _ (bm j) i) AB f (fun i j=>JL _ _ (hvF i j)) fn af
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (σs t) J0
  let src := pairRegularSites A B
  have sm i : src i∈centroidBlocks C := by
    refine Fin.addCases (motive:=fun i=>src i∈centroidBlocks C) ?_ ?_ i
    · intro i;change src (pairRegularA i)∈centroidBlocks C
      simpa only [src,pairRegular_A] using am i
    · intro i;change src (pairRegularB i)∈centroidBlocks C
      simpa only [src,pairRegular_B] using bm i
  have rf i j : F i≠src j := by
    refine Fin.addCases (motive:=fun j=>F i≠src j) ?_ ?_ j
    · intro j;change F i≠src (pairRegularA j)
      simpa only [src,pairRegular_A] using Fd i j
    · intro j;change F i≠src (pairRegularB j)
      simpa only [src,pairRegular_B] using FB i j
  let tag : CentroidBlock m→Fin (k+2) := fun D=>
    if h : ∃ j,F j=D then (Classical.choose h).succ else 0
  have ta i : tag (src i)=0 := by
    have ne : ¬∃ j,F j=src i := fun ⟨j,h⟩=>rf j i h
    simp only [tag,dite_eq_right ne]
  have tf i : tag (F i)=i.succ := by
    have e : ∃ j,F j=F i := ⟨i,rfl⟩
    simp only [tag,dite_eq_left e,Fin.succ_inj]
    exact Fi (Classical.choose_spec e)
  exact ⟨ψ,ψs,target_macro_limit_edges_energy C hfull reg ho (fun t=>X (ψ t))
    (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ψs) (fun t=>T (ψ t))
    src F sm fm tag ta tf θ pθ mθ φ φ0 φ1 edge⟩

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
