import AWGNFamilyDensityCommonSubsequence
import AWGNSimplexFamilyIndependentCompactDropSevenResidual
import AWGNVariableSimplexSubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites joinVectors)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

structure FourteenthVariableSimplexFrameSevenResidual {m n q : Nat} {k : Fin q→Nat}
    (good : CentroidBlock m→Prop) (Z : Nat→CentroidBlock m→Fin (n+7)→R) (s : Nat→R) (K : R)
    (A : (i : Fin q)→Fin (k i+1)→CentroidBlock m) (ω : CentroidBlock m→R)
    (v : CentroidBlock m→Fin (n+7)→R) (l : (i : Fin q)→Fin (k i+1)→R) where
  W : Nat→Fin n→Fin (n+7)→R
  W0 : Fin n→Fin (n+7)→R
  WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)
  o : Fin n→CentroidBlock m
  H : R
  Q : R
  S : R
  G : R
  frame : PhysicalMixedFrameTail Z W o good s K H Q S G
  iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)
  iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)
  cov : ∀ i,DensitySimplexCover W W0 Z o good s K S (A i) v (l i) id

set_option maxHeartbeats 27000000 in
theorem fourteenth_actual_variable_simplex_frameSevenResidual {m n q : Nat} (k : Fin q→Nat)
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
    (A : (i : Fin q)→Fin (k i+1)→CentroidBlock m) (am : ∀ i j,A i j∈centroidBlocks C)
    (l : (i : Fin q)→Fin (k i+1)→R) (lp : ∀ i j,0<l i j) (lm : ∀ i,finSum (l i)=1)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (aff : ∀ i (c : Fin (k i+1)→R),finSum c=0→coordinates (fun j=>val (A i j)) c=(fun _=>0)→∀ j,c j=0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      Nonempty (FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled X T (σ t))
        (fun t=>(1:R)/T (σ t)) K A ω val l) := by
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
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let good := fun D=>D∈centroidBlocks C
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : good D) := L0 _ _ (invL D h).1
  have zv D (h : good D) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨σ,ss,⟨pk⟩⟩ := physical_density_family_common_subsequence k W e0 Wl Z o good s' K H Q Sa Ga frame
    A am ω val l lp lm lz aff zl zv
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  refine ⟨fun t=>τ (σ t),fun t=>Nat.add_lt_add_right (ss t) J0,⟨?_⟩⟩
  exact ⟨fun t=>W (σ t),e0,fun i j=>Lσ _ _ (Wl i j),o,H,Q,Sa,Ga,
    physical_mixed_frame_along_strict_steps Z W o good s' K H Q Sa Ga σ ss frame,
    (fun D h=>Lσ _ _ (zl D h)),(fun D h j=>Lσ _ _ (zv D h j)),pk⟩

set_option maxHeartbeats 11000000 in
theorem FourteenthVariableSimplexFrameSevenResidual.independent_energy {m n f q a b d : Nat} {k : Fin q→Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[]) (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin (n+7)→R) (xL : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T s : Nat→R) (K : R) (size : a+d+b=7) (pos : 0<q+f)
    (A : (i : Fin q)→Fin (k i+1)→CentroidBlock m) (am : ∀ i j,A i j∈centroidBlocks C)
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k)
    (D : Fin b→CentroidBlock m) (dm : ∀ i,D i∈centroidBlocks C)
    (da : ∀ i j k,D i≠A j k) (df : ∀ i j,D i≠F j)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ i,ω (D i)=0)
    (l : (i : Fin q)→Fin (k i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin a→Sigma (fun i : Fin q=>Fin (k i+1)))
    (EI : CoordinateIndependent (fun j=>v (A (pick j).1 (pick j).2)))
    (eD : ∀ i j k,dot (v (A i j)) (v (D k))=0) (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) s K A ω v l)
    (ind : ∀ z (E : Fin z→Fin q),Function.Injective E→(∀ i,(P.cov (E i)).pk.weight=0)→
      CoordinateIndependent (joinVectors (fun i=>v (D i)) (fun i=>(P.cov (E i)).pk.val)))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((q+f-d:Nat):R))*(((q+f-d:Nat):R))-((q+f-d:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  let pk := fun i=>(P.cov i).pk
  have edges := simplex_family_drop_independent_compact_profilesSevenResidual size P.W P.W0 P.WL (centroidCodeScaled X T)
    P.o (fun D=>D∈centroidBlocks C) (fun i=>k i+1) A am aa F fm fi fa D dm da df s K P.H P.Q P.S P.G
    P.frame ω v az dz l lp lz pick EI eD off pk y yl P.iw P.iv ind
  exact variable_simplex_family_subtarget_energy k C full reg ho X xL T pos A F am fm
    (fun i j z=>Ne.symm (fa z i j)) aa fi (fun t i=>(pk i).α t)
    (fun t i j=>le_of_lt ((pk i).ap t j)) (fun t i=>(pk i).am t) φ φ0 φ1 edges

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
