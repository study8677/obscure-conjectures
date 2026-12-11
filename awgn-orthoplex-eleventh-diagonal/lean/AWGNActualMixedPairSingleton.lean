import AWGNPhysicalMixedOwnerDispatch
import AWGNWeightedFrameProjectionSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def PhysicalMixedFrameTail {m n d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) : Prop :=
  (∀ D,good D→RealConverges (fun t=>s t*centroidRawProfile (Z t D)) 0) ∧
  (∀ t,0≤s t) ∧ 0≤H ∧ 0≤Q ∧ 0≤S ∧ 0≤G ∧
  (∀ i,good (o i)) ∧ (∀ t,CoordinateIndependent (W t)) ∧
  (∃ W0 : Fin n→Fin d→R,∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) ∧
  (∀ t i D,good D→o i=D→dot (W t i) (Z t D)=0) ∧
  (∀ t i j,o i=o j→axisDefect (W t) i j=0) ∧
  (let N := fun t D=>centroidRawProfile (Z t D)
   (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) ∧
   (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) ∧
   (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) ∧
   (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) ∧
   (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) ∧
   (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K))

set_option maxHeartbeats 1000000 in
/-- Actual all-singular sixth-diagonal pair branch, assuming only the
opposite projected limit shape plus the original centroid hypotheses. -/
theorem actual_mixed_pair_singleton_subsequence {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i,B≠A i) (Fd : ∀ i j,F i≠A j) (FB : ∀ i,F i≠B)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+3)→R) (f : Fin k→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0)
    (opp : dot (val (A 1)) (val (A 0))<0)
    (rel : ∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*val (A 0) j+b*val (A 1) j=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ J : Nat,∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T (σ t+J)*T (σ t+J)) (X (σ t+J))) ∨
       ∃ W : Nat→Fin n→Fin (n+3)→R, ∃ o : Fin n→CentroidBlock m,
       ∃ H Q S G : R,
       PhysicalMixedFrameTail (fun t D=>centroidCodeScaled X T (t+J) D) W o
         (fun D=>D∈centroidBlocks C) (fun t=>(1:R)/T (t+J)) K H Q S G ∧
       MixedOpposingOwnerResidual W (fun t D=>centroidCodeScaled X T (t+J) D) o A B K (fun t=>(1:R)/T (t+J)) (val B) f σ) := by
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
  obtain ⟨σ,hσ,decision⟩ := physical_mixed_owner_dispatch W e0 Wi
    (fun i j=>convergence_after_common_tail _ _ (e0l i j) J0) o A B F
    (fun t=>z (τ t)) (fun D=>D∈centroidBlocks C) om am bm fm Bd Fd FB
    (fun t=>s (τ t)) K H Q Sa Ga (fun t=>s0 (τ t)) H0 Qp (le_of_lt Sa0) (le_of_lt Ga0)
    (fun t=>w (τ t)) ω val (fun t=>w0 (τ t))
    (fun D Dg=>convergence_after_common_tail _ _ (wl D Dg) J0)
    (fun D Dg j=>convergence_after_common_tail _ _ (vl D Dg j) J0)
    mass az bz opp rel f (fun i j=>convergence_after_common_tail _ _ (hvF i j) J0)
    zsh gc xc sm sharpW sharpD ct
  refine ⟨J0,σ,hσ,?_⟩
  rcases decision with ⟨α,a0,a1,edges⟩|res
  · left
    exact mixed_macro_limit_edges_energy C hfull reg ho (fun t=>X (τ (σ t)))
      (fun i j=>limit_along_strict_steps _ _ (convergence_after_common_tail _ _ (hX i j) J0) σ hσ)
      (fun t=>T (τ (σ t))) A F am fm r ra rf α a0 a1 φ φ0 φ1 edges
  · right
    refine ⟨W,o,H,Q,Sa,Ga,?_,res⟩
    refine ⟨zsh,fun t=>s0 (τ t),H0,Q0,le_of_lt Sa0,le_of_lt Ga0,om,Wi,⟨e0,fun i j=>convergence_after_common_tail _ _ (e0l i j) J0⟩,?_,?_,gc,xc,sm,sharpW,sharpD,ct⟩
    · intro t i D Dg E
      exact (HE' t).1 (p i) D Dg E
    · intro t i j E
      rw [rot]
      exact (HE' t).2.2.2.1 (p i) (p j) E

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
