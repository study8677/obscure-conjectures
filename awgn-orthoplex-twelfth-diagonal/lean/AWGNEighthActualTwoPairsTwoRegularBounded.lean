import AWGNTwoPairsTwoRegularBounded
import AWGNEighthActualThreePairsSingletonEnergy
import AWGNTwoVariableMacrosTargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 28000000 in
theorem eighth_actual_two_pairs_two_regular_bounded_subsequence {m n f : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→Fin 2→CentroidBlock m) (D : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (dm : ∀ k,D k∈centroidBlocks C) (da : ∀ k i j,D k≠A i j) (df : ∀ k i,D k≠F i)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b) (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (y : Fin f→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ k,ω (D k)=0)
    (DE : ∀ i k,dot (val (A i 0)) (val (D k))=0)
    (DI : CoordinateIndependent (fun k=>val (D k)))
    (off : ∀ i j,i≠j→dot (val (D i)) (val (D j))≤0)
    (opp : ∀ i,dot (val (A i 1)) (val (A i 0))<0)
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (orth : ∀ i j,i≠j→dot (val (A i 0)) (val (A j 0))=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
      ∃ (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
        (o : Fin n→CentroidBlock m) (H Q S G : R), 
        let Z := fun t=>centroidCodeScaled X T (σ t)
        let s := fun t=>(1:R)/T (σ t)
        let good := fun D=>D∈centroidBlocks C
        ∃ (_fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
          (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S val id),
          0<Q ∧ (∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) ∧
          (∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)) ∧
          (∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (val D j)) ∧
          (∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) ∧ ∃ i,(pk i).weight=0) := by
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
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : D∈centroidBlocks C) := L0 _ _ (invL D h).1
  have zv D (h : D∈centroidBlocks C) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨η,es,P⟩ := physical_synchronous_covering_compact_pairs_four (k:=2) W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) A am s' K H Q Sa Ga Qp frame ω val az opp mass zl zv
  let pk := fun i=>Classical.choice (P i)
  let ψ := fun t=>τ (η t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (es t) J0
  have He (Y : Nat→R) (b : R) (h : RealConverges Y b) := limit_along_strict_steps Y b h η es
  have Hψ (Y : Nat→R) (b : R) (h : RealConverges Y b) := limit_along_strict_steps Y b h ψ ψs
  have AP i : 0<dot (val (A i 0)) (val (A i 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (am i 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
  have EI : CoordinateIndependent (fun i=>val (A i 0)) :=
    AwgnFieldProjection.orthogonal_independent _ (fun i z=>by have c:=AP i;grind only) orth
  refine ⟨ψ,ψs,?_⟩
  by_cases bound : ∀ i,0<(pk i).weight
  · left
    have ed := (two_bounded_pairs_two_regular_target_edges W e0 Wl Z o (fun D=>D∈centroidBlocks C)
      A am dis F fm fi fd s' K H Q Sa Ga frame ω val az l lp lz D dm dz da df η es pk y
      (fun i j=>L0 _ _ (hvF i j)) EI DI DE off bound zl zv).2
    let M : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>
      Fin.cases (coordinates (fun i=>z (ψ t) (A 0 i)) ((pk 0).α t))
        (Fin.cases (coordinates (fun i=>z (ψ t) (A 1 i)) ((pk 1).α t)) (fun i=>z (ψ t) (F i)))
    let fresh : Fin (f+2)→Fin (2+f) := Fin.cast (by omega)
    have eq t i : M t i=
        Fin.addCases (fun a=>coordinates (fun j=>Z (η t) (A a j)) ((pk a).α t)) (fun i=>Z (η t) (F i)) (fresh i) := by
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>?_) i) i
      · have H : fresh 0=Fin.castAdd f 0 := Fin.ext rfl
        rw [H,Fin.addCases_left];rfl
      · have H : fresh (0:Fin (f+1)).succ=Fin.castAdd f 1 := Fin.ext rfl
        rw [H,Fin.addCases_left];rfl
      · have H : fresh j.succ.succ=Fin.natAdd 2 j := Fin.ext (by change j.val+1+1=2+j.val;omega)
        rw [H,Fin.addCases_right];rfl
    have E i j (ne : i≠j) : ∃ L:R,0≤L ∧ RealConverges (fun t=>dot (M t i) (M t j)) L := by
      simp only [eq]
      exact ed _ _ (fun h=>ne (Fin.ext (congrArg (fun i : Fin (2+f)=>i.val) h)))
    have E' (i j : Fin (f+2)) : ∃ L:R,0≤L ∧ (i≠j→RealConverges (fun t=>dot (M t i) (M t j)) L) := by
      by_cases N : i≠j
      · obtain ⟨L,L0,H⟩ := E i j N
        exact ⟨L,L0,fun _=>H⟩
      · exact ⟨0,AwgnFieldToolkit.le_refl,fun ne=>False.elim (N ne)⟩
    let score := fun e : Fin (f+2)×Fin (f+2)=>Classical.choose (E' e.1 e.2)
    have edges := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0) score
      (fun i j ne=>(Classical.choose_spec (E' i j)).2 ne)
      (fun i j _=>by
        change AwgnFieldProjection.finSum (fun _ : Fin 0=>(0:R)*0)≤score (i,j)
        rw [AwgnFieldProjection.finSum_zero_size]
        exact (Classical.choose_spec (E' i j)).1)
    rw [Nat.sub_zero] at edges
    exact two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>Hψ _ _ (hX i j)) (fun t=>T (ψ t)) (A 0) (A 1) F (am 0) (am 1) fm
      (dis 0 1 (by decide)) (fun i j=>fd i 0 j) (fun i j=>fd i 1 j) fi
      (pk 0).α (pk 1).α (fun t i=>le_of_lt ((pk 0).ap t i)) (pk 0).am
      (fun t i=>le_of_lt ((pk 1).ap t i)) (pk 1).am φ φ0 φ1 edges
  · right
    let fr := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga η es frame
    refine ⟨fun t=>W (η t),e0,o,H,Q,Sa,Ga,fr,
      (fun i=>?_ ),Qp,(fun i j=>He _ _ (Wl i j)),(fun D d=>He _ _ (zl D d)),
      (fun D d j=>He _ _ (zv D d j)),(fun i j=>Hψ _ _ (hvF i j)),?_⟩
    · exact (pk i).rebase (fun t=>t) (fun t=>Nat.lt_succ_self t)
    · by_cases h : ∃ i,(pk i).weight=0
      · exact h
      · exact False.elim (bound (fun i=>by
          have M := (pk i).weight0
          have Z : (pk i).weight≠0 := fun z=>h ⟨i,z⟩
          grind only))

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
