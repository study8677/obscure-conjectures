import AWGNTenthActualTwoPairsThreeRegularBegin
import AWGNPairTriangleTwoRegularLabels
import AWGNPhysicalTriangleSimplexPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

structure PairTriangleTwoRegularDivergentPacket {m n f : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (L : PairTriangleTwoRegularLabels base ω v) (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (s : Nat→R) (K : R) where
  W : Nat→Fin n→Fin (n+5)→R
  W0 : Fin n→Fin (n+5)→R
  WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)
  o : Fin n→CentroidBlock m
  H : R
  Q : R
  Sa : R
  Ga : R
  frame : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q Sa Ga
  pp : PairCoveringCompactOnFive W W0 Z o (fun D=>D∈base) (L.A 0) s K Sa v id
  c : R
  cp : 0<c
  op : ∀ j,v (L.A 0 (1:Fin 2)) j= -(c*v (L.A 0 (0:Fin 2)) j)
  pt : SimplexCompactCovering W W0 Z o (fun D=>D∈base) (L.A 1) s K Sa v id
  pk : ∀ i,SimplexCompactCovering W W0 Z o (fun D=>D∈base) (L.A i) s K Sa v id
  pke : pk 0=simplex_covering_from_opposite_pair_five pp c op
  pte : pk 1=pt
  lam : Nat→Fin 3→R
  den : Nat→R
  lamP : ∀ t i,0<lam t i
  lamL : ∀ i,RealConverges (fun t=>lam t i) (L.l 1 i)
  denP : ∀ t,0<den t
  dense : ∀ t i,pt.α t i=lam t i*compactSiteWeight (fun _ : Fin 1=>Z t (L.A 1 i)) 0/den t
  iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)
  iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)
  yf : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)
  b : Fin (2+f)→Fin 2→R
  b0 : ∀ i a,0≤b i a
  be : ∀ i,(Fin.addCases (fun i=>(pk i).val) y : Fin (2+f)→Fin (n+5)→R) i=
    (fun j=> -(coordinates (fun a=>v (L.D a)) (b i) j))
  sep : ∀ i a a',b i a=0→0<b i a'→dot (v (L.D a)) (v (L.D a'))=0
  route : ∃ i : Fin 2,(pk i).weight=0 ∧ ∃ c : Fin 2→R,(∀ a,0≤c a) ∧
    (pk i).val=(fun j=> -(coordinates (fun i=>v (L.D i)) c j)) ∧
    (∃ a,0<c a) ∧
    (∀ a b,c a=0→0<c b→dot (v (L.D a)) (v (L.D b))=0) ∧
    (∀ a,0<c a→∀ j,i≠j→dot (v (L.D a)) (pk j).val=0) ∧
    (∀ a,0<c a→∀ j,dot (v (L.D a)) (y j)=0)

set_option maxHeartbeats 20000000 in
theorem tenth_actual_pair_triangle_two_regular_begin {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L : List (AwgnFieldProjection.VectorBlock R (n+5))} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (val : CentroidBlock m→Fin (n+5)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (Lab : PairTriangleTwoRegularLabels (centroidBlocks C) ω val)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠Lab.A j a) (df : ∀ a i,Lab.D a≠F i) (y : Fin f→Fin (n+5)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
      Nonempty (PairTriangleTwoRegularDivergentPacket (centroidBlocks C) ω val Lab F y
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
  let A : Fin 1→Fin 2→CentroidBlock m := fun _=>Lab.A (0:Fin 2)
  let l : Fin 1→Fin 2→R := fun _=>Lab.l (0:Fin 2)
  have lp (i : Fin 1) : ∀ j,0<l i j := Lab.lp 0
  have lz (i : Fin 1) : coordinates (fun j=>val (A i j)) (l i)=(fun _=>0) := Lab.lz 0
  have pos (i : Fin 1) : 0<dot (val (A i 0)) (val (A i 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (Lab.am 0 (0:Fin 2))
    rw [Lab.az 0 (0:Fin 2),AwgnFieldToolkit.zero_add] at H
    exact H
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
    have E : val (A i 1)=(fun j=>(-cA i)*val (A i 0) j) := by funext j;rw [opp i j];grind only
    rw [E,dot_scale_left_real]
    have H := AwgnFieldToolkit.mul_pos (cp i) (pos i)
    grind only
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : D∈centroidBlocks C) := L0 _ _ (invL D h).1
  have zv D (h : D∈centroidBlocks C) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨σ,ss,non⟩ := physical_synchronous_covering_compact_pairs_five W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) A (fun _=>Lab.am 0) s' K H Q Sa Ga Qp frame ω val
    (fun _=>Lab.az 0) on mass zl zv
  let pk0 := Classical.choice (non 0)
  let Fσ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga σ ss frame
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  obtain ⟨δ,ds,tri,lam,den,lamP,lamL,denP,dense⟩ :=
    physical_triangle_simplex_covering_with_weights (fun t=>W (σ t)) e0 (fun i j=>Lσ _ _ (Wl i j))
      (fun t=>Z (σ t)) o (fun D=>D∈centroidBlocks C) (fun t=>s' (σ t)) K H Q Sa Ga Fσ
      (Lab.A 1) (Lab.am 1) ω val (Lab.l 1) (Lab.lp 1) (Lab.lm 1) (Lab.lz 1) (Lab.aff 1)
      (fun D h=>Lσ _ _ (zl D h)) (fun D h j=>Lσ _ _ (zv D h j))
  let η := fun t=>σ (δ t)
  have hs : StrictSteps η := strict_steps_compose_sequences σ δ ss ds
  let ψ := fun t=>τ (η t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (hs t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let Lη := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h η hs
  let Fη := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga η hs frame
  let pp := pk0.rebase δ ds
  let pt := tri.rebase id (fun t=>Nat.lt_succ_self t)
  let pk : ∀ i,SimplexCompactCovering (fun t=>W (η t)) e0 (fun t=>z (ψ t)) o
      (fun D=>D∈centroidBlocks C) (Lab.A i) (fun t=>s (ψ t)) K Sa val id :=
    Fin.cases (motive:=fun i=>SimplexCompactCovering (fun t=>W (η t)) e0 (fun t=>z (ψ t)) o
      (fun D=>D∈centroidBlocks C) (Lab.A i) (fun t=>s (ψ t)) K Sa val id)
      (simplex_covering_from_opposite_pair_five pp (cA 0) (opp 0)) (fun j=>by obtain rfl : j=0 := Subsingleton.elim _ _;exact pt)
  have g := two_simplexes_two_regular_full_polar_routes (fun t=>W (η t)) e0 (fun i j=>Lη _ _ (Wl i j))
    (fun t=>z (ψ t)) o (fun D=>D∈centroidBlocks C) pairTriangleArity Lab.A Lab.am Lab.aa
    F fm fi fd (fun t=>s (ψ t)) K H Q Sa Ga Fη
    ω val Lab.az Lab.l Lab.lp Lab.lz Lab.D Lab.dm Lab.dz Lab.ad df pairTriangleTail Lab.ei Lab.dd
    (fun i j=>Lab.eo (pairTriangleTail i).1 (pairTriangleTail i).2 j) Lab.dn pk y (fun i j=>L1 _ _ (hvF i j))
    (fun D h=>Lη _ _ (zl D h)) (fun D h j=>Lη _ _ (zv D h j))
  rcases g with edges | ⟨b,b0,be,sep,route⟩
  · refine ⟨ψ,ψs,Or.inl ?_⟩
    let tail : Fin 2→Nat := Fin.cases 1 (fun _=>2)
    have H := dependent_family_subtarget_energy (f:=f) (target:=2+f) tail (by omega)
      C hfull reg ho (fun t=>X (ψ t)) (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t))
    have dim : ∀ i,tail i+1=pairTriangleArity i := Fin.cases
      (motive:=fun i=>tail i+1=pairTriangleArity i) rfl (fun _=>rfl)
    let B := fun i j=>Lab.A i (Fin.cast (dim i) j)
    let β := fun t i j=>(pk i).α t (Fin.cast (dim i) j)
    have E t i : coordinates (fun j=>z (ψ t) (B i j)) (β t i)=coordinates (fun j=>z (ψ t) (Lab.A i j)) ((pk i).α t) := by
      funext k
      exact cast_fin_sum (dim i) (fun j=>(pk i).α t j*z (ψ t) (Lab.A i j) k)
    exact H B F (fun i j=>Lab.am i _) fm (fun i j k=>Ne.symm (fd k i _))
      (fun i j ne a b=>Lab.aa i j ne _ _) fi β
      (fun t i j=>le_of_lt ((pk i).ap t _)) (fun t i=>(cast_fin_sum (dim i) ((pk i).α t)).trans ((pk i).am t)) φ φ0 φ1
      (by
        change HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2) (fun i=>coordinates (fun j=>z (ψ t) (B i j)) (β t i))
          (fun i=>z (ψ t) (F i)))
        simpa only [E] using edges)
  · exact ⟨ψ,ψs,Or.inr ⟨⟨(fun t=>W (η t)),e0,(fun i j=>Lη _ _ (Wl i j)),o,H,Q,Sa,Ga,Fη,
      pp,cA 0,cp 0,opp 0,pt,pk,rfl,rfl,lam,den,lamP,lamL,denP,dense,
      (fun D h=>Lη _ _ (zl D h)),(fun D h j=>Lη _ _ (zv D h j)),
      (fun i j=>L1 _ _ (hvF i j)),b,b0,be,sep,route⟩⟩⟩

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
