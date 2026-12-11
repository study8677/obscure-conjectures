import AWGNPhysicalTwoOppositePairsScores
import AWGNTwoMacroLineEnergy
import AWGNBoundedMacroAllScoresEnergy
import AWGNPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4600000 in
theorem actual_two_opposite_pairs_nonzero_receiver_subsequence {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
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
    (val : CentroidBlock m→Fin (n+3)→R) (f : Fin k→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (alive : ∃ i j,f i j≠0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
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
  obtain ⟨σ,σs,α,β,α0,β0,α1,β1,out⟩ := physical_two_opposite_pairs_common_line_scores W e0 Wi
    (fun i j=>JL _ _ (e0l i j)) o A (fun t=>z (τ t)) (fun D=>D∈centroidBlocks C) om am (fun t=>s (τ t))
    K H Q Sa Ga (fun t=>s0 (τ t)) H0 Qp (le_of_lt Sa0) (le_of_lt Ga0) (fun t=>w (τ t)) ω val
    (fun t=>w0 (τ t)) (fun D dg=>JL _ _ (wl D dg)) (fun D dg j=>JL _ _ (vl D dg j)) mass az oppA
    B bm Bd bz oppB cA cB ca cb relA relB AB F f fm fp Fd FB Fi (fun i j=>JL _ _ (hvF i j))
    zsh gc xc sm sharpW sharpD ct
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
  refine ⟨ψ,ψs,?_⟩
  rcases out with ⟨v,vp,h,Ucap,Ulim⟩|ea|eb|H
  · let src : Fin (k+2)→Fin 2→CentroidBlock m := Fin.cases A (Fin.cases B (fun i _=>F i))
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
    let M : Nat→Fin (k+2)→Fin (n+3)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>z (ψ t) (F i)))
    have eq t i : coordinates (fun j=>centroidCodeScaled Y S t (src i j)) (wt t i)=M t i := by
      refine Fin.cases rfl (fun i=>?_) i
      refine Fin.cases rfl (fun i=>?_) i
      funext l
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)*z (ψ t) (F i) l+(0*z (ψ t) (F i) l+0)=z (ψ t) (F i) l
      grind only
    exact rank_one_macro_limit_energy (by decide : 0<2) C hfull reg ho Y YL S src r ret mem wt w0' w1'
      K v (le_of_lt vp) h φ φ0 φ1
      (fun i j ne t=>by simpa only [eq] using Ucap i j ne t)
      (fun i j ne=>by simpa only [eq] using Ulim i j ne)
  · exact bounded_macro_all_scores_energy C hfull reg ho Y YL S A F am fm rt rA rF α α0 α1 φ φ0 φ1 ea
  · exact bounded_macro_all_scores_energy C hfull reg ho Y YL S B F bm fm rt rB rF β β0 β1 φ φ0 φ1 eb
  · obtain ⟨i,j,hf⟩ := alive
    rw [H i] at hf
    exact False.elim (hf rfl)

theorem actual_two_opposite_pairs_nonzero_receiver_lower {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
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
    (val : CentroidBlock m→Fin (n+3)→R) (f : Fin k→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (alive : ∃ i j,f i j≠0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro δ ds
  have DL (Y : Nat→R) (x : R) (h : RealConverges Y x) := limit_along_strict_steps Y x h δ ds
  obtain ⟨σ,_,H⟩ := actual_two_opposite_pairs_nonzero_receiver_subsequence C hfull reg ho (fun t=>X (δ t)) (fun i j=>DL _ _ (hX i j))
    (fun t=>T (δ t)) A B F Bd Fd FB Fi am bm fm r ra rb rf rank K hk0 (fun t=>ht (δ t))
    (divergence_along_strict_steps _ hT δ ds) (fun t=>cap (δ t)) (fun t=>w (δ t)) ω val f
    (fun t=>w0 (δ t)) (fun D dg=>DL _ _ (wl D dg)) (fun D dg j=>DL _ _ (vl D dg j)) mass az bz fp oppA oppB
    cA cB ca cb relA relB AB alive (fun i j=>DL _ _ (hvF i j)) φ φ0 φ1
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
