import AWGNFullTailRankOneGuardRoutesSeven
import AWGNSynchronousDensityFamiliesSix
import AWGNDependentFamilyEnergyFive
import AWGNMixedDependentFamilyEnergy
import AWGNFourteenthActualSingleSimplexLowHeightSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem actual_full_tail_rank_one_guard_energy_seven {m n f q : Nat}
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
    (a : Fin (q+1)→Nat)
    (A : (i : Fin (q+1))→Fin (a i+1)→CentroidBlock m)
    (am : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (az : ∀ i j,ω (A i j)=0)
    (D : CentroidBlock m) (dm : D∈centroidBlocks C) (dz : ω D=0)
    (da : ∀ i j,D≠A i j) (ad : ∀ i j,dot (val (A i j)) (val D)=0)
    (l : (i : Fin (q+1))→Fin (a i+1)→R)
    (lp : ∀ i j,0<l i j) (lm : ∀ i,finSum (l i)=1)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (aff : ∀ i (c : Fin (a i+1)→R),finSum c=0→coordinates (fun j=>val (A i j)) c=(fun _=>0)→∀ j,c j=0)
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>val (A i j.succ)))
    (pick : Fin 6→Sigma (fun i : Fin (q+1)=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>val (A (pick i).1 (pick i).2)))
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k) (df : ∀ i,F i≠D) (y : Fin f→Fin (n+7)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((q+1+f:Nat):R))*(((q+1+f:Nat):R))-((q+1+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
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
  obtain ⟨σ,ss,packs⟩ := physical_synchronous_density_simplex_family a W e0 Wl Z o good s' K H Q Sa Ga frame A am ω val l lp lm lz aff zl zv
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (ss t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  let W' := fun t=>W (σ t)
  let Z' := fun t=>z (ψ t)
  let sS := fun t=>s (ψ t)
  let Fσ := physical_mixed_frame_along_strict_steps Z W o good s' K H Q Sa Ga σ ss frame
  let pack := fun i=>(Classical.choice (packs i)).rebase id (fun t=>Nat.lt_succ_self t)
  let pk := fun i=>(pack i).pk
  have sp t : 0<sS t := inverse_positive_of_positive _ (ht (ψ t))
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have p := mass D dm
    rwa [dz,AwgnFieldToolkit.zero_add] at p
  have vL D h j := Lσ _ _ (zv D h j)
  have wL D h := Lσ _ _ (zl D h)
  rcases full_tail_rank_one_guard_routes_seven a W' e0 (fun i j=>Lσ _ _ (Wl i j)) Z' o good sS K H Q Sa Ga
    hk0 sp Fσ A am ai aa D dm da F fm fi fd df val ω az dz l lp lz ta ad dp pick EI pk
    (fun i wz=>(pack i).centered (fun i j=>Lσ _ _ (Wl i j)) Fσ (am i) wz (lp i) (lm i) (lz i) (fun j=>vL _ (am i j)))
    y (fun i j=>L1 _ _ (hvF i j)) wL vL with ed|⟨i,ρ,rs,θ,θ0,θ1,ed⟩
  · refine ⟨ψ,ψs,?_⟩
    exact dependent_family_target_dot_edges_energy a (by omega) C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t)) A F am fm (fun i j k=>Ne.symm (fd k i j)) aa fi
      (fun t i=>(pk i).α t) (fun t i j=>le_of_lt ((pk i).ap t j)) (fun t i=>(pk i).am t) φ φ0 φ1 ed
  · let ix := omitFamilyIndex i
    let χ := fun t=>ψ (ρ t)
    have χs := strict_steps_compose_sequences ψ ρ ψs rs
    let A' := appendReservedOwner (A i) D
    have am' j : A' j∈centroidBlocks C := Fin.addCases (motive:=fun j=>A' j∈centroidBlocks C)
      (fun j=>by simpa only [A',append_reserved_owner_left] using am i j)
      (fun _=>by simpa only [A',append_reserved_owner_right] using dm) j
    have dis' j k l : A' j≠A (ix k) l := Fin.addCases (motive:=fun j=>A' j≠A (ix k) l)
      (fun j=>by simpa only [A',append_reserved_owner_left] using aa i (ix k) (Ne.symm (omitFamilyIndex_not i k)) j l)
      (fun _=>by simpa only [A',append_reserved_owner_right] using da (ix k) l) j
    have fd' j k : A' j≠F k := Fin.addCases (motive:=fun j=>A' j≠F k)
      (fun j=>by simpa only [A',append_reserved_owner_left] using Ne.symm (fd k i j))
      (fun _=>by simpa only [A',append_reserved_owner_right] using Ne.symm (df k)) j
    refine ⟨χ,χs,?_⟩
    have key : (q+f)+1=q+1+f := by omega
    rw [←key]
    exact mixed_first_dependent_simplex_family_energy (fun j=>a (ix j)) C hfull reg ho
      (fun t=>X (χ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t))
      A' (fun j=>A (ix j)) F am' (fun j=>am (ix j)) fm dis' fd'
      (fun i j k=>Ne.symm (fd k (ix i) j)) (fun i j ne=>aa _ _ (fun e=>ne (omitFamilyIndex_inj _ e))) fi
      θ (fun t j=>(pk (ix j)).α (ρ t)) θ0 θ1 (fun t j l=>le_of_lt ((pk (ix j)).ap (ρ t) l))
      (fun t j=>(pk (ix j)).am (ρ t)) φ φ0 φ1 ed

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
