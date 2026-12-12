import AWGNMixedFirstFourAtomAntipodalFamilyEnergy
import AWGNThreePairEnergyRetractions
import AWGNAntipodalDoubleDivergenceMergeSevenResidual
import AWGNSixPairsCompactLineSevenResidual
import AWGNSixHeavyNormalProbeSpanSevenResidual
import AWGNMixedFirstAntipodalFamilyEnergy
import AWGNEighthTriangleRegularActualEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def spare_four_of_sixSevenResidual (a b : Fin 6) (i : Fin 4) : Fin 6 :=
  ⟨if i.val<min a.val b.val then i.val else if i.val+1<max a.val b.val then i.val+1 else i.val+2,
    by have h := i.isLt
       split
       · exact Nat.lt_trans h (by decide)
       · split <;> omega⟩

theorem spare_four_of_six_validSevenResidual : ∀ (a b : Fin 6) (i : Fin 4),a≠b→
    spare_four_of_sixSevenResidual a b i≠a ∧ spare_four_of_sixSevenResidual a b i≠b := by decide

theorem spare_four_of_six_injectiveSevenResidual : ∀ (a b : Fin 6) (i j : Fin 4),a≠b→
    spare_four_of_sixSevenResidual a b i=spare_four_of_sixSevenResidual a b j→i=j := by decide

theorem spare_four_of_six_coversSevenResidual : ∀ (a b i : Fin 6),a≠b→
    i=a ∨ i=b ∨ ∃ j,i=spare_four_of_sixSevenResidual a b j := by decide

set_option maxHeartbeats 28000000 in
theorem fourteenth_actual_six_pairs_energy_subsequenceSevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 6→Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (AI : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b) (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+7)→R) (y : Fin f→Fin (n+7)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 6→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (orth : ∀ i j,i≠j→dot (val (A i 0)) (val (A j 0))=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+5:Nat):R))*(((f+5:Nat):R))-((f+5:Nat):R))-ε≤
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
  have pos i : 0<dot (val (A i 0)) (val (A i 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (am i 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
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
    have E : val (A i 1)=(fun j=>(-cA i)*val (A i 0) j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_left_real]
    have H := AwgnFieldToolkit.mul_pos (cp i) (pos i)
    grind only
  let E := fun i=>val (A i 0)
  have EI : CoordinateIndependent E := AwgnFieldProjection.orthogonal_independent E
    (fun i h=>by have H:=pos i;change dot (val (A i 0)) (val (A i 0))=0 at h;grind only) orth
  let L0 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>convergence_after_common_tail Y u h J0
  let Z := fun t=>z (τ t)
  let s' := fun t=>s (τ t)
  have Wl i j := L0 _ _ (e0l i j)
  have zl D (h : D∈centroidBlocks C) := L0 _ _ (invL D h).1
  have zv D (h : D∈centroidBlocks C) j := L0 _ _ ((invL D h).2 j)
  obtain ⟨σ,ss,non⟩ := physical_synchronous_covering_compact_pairs_universalResidual W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) A am s' K H Q Sa Ga Qp frame ω val az on mass zl zv
  let pk := fun i=>Classical.choice (non i)
  obtain ⟨x,c,xp,xN,eq,cNZ,rel⟩ := six_pairs_on_common_compact_lineSevenResidual W e0 Wl Z o
    (fun D=>D∈centroidBlocks C) A am dis F fm fi fd s' K H Q Sa Ga frame ω val az l lp lz EI σ ss pk y
    (fun i j=>L0 _ _ (hvF i j)) zl zv
  let ψ := fun t=>τ (σ t)
  have ψs : StrictSteps ψ := fun t=>Nat.add_lt_add_right (ss t) J0
  let L1 := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h ψ ψs
  let U := fun t i=>coordinates (fun j=>z (ψ t) (A i j)) ((pk i).α t)
  let P := fun t i=>orthogonalResidual (fun j=>W (σ t) ((pk i).p j)) ((pk i).h t) (U t i)
  let Raw : Nat→Fin (6+f)→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>z (ψ t) (F i))
  let Proj : Nat→Fin (6+f)→Fin (n+7)→R := fun t=>Fin.addCases (P t) (fun i=>z (ψ t) (F i))
  let scale : Nat→Fin (6+f)→R := fun t i=>Fin.addCases
    (fun a=>compactSiteWeight (fun _ : Fin 1=>P t a) 0) (fun _ : Fin f=>1) i
  let g : Fin (6+f)→R := fun i=>Fin.addCases (fun a=>(pk a).weight) (fun _ : Fin f=>1) i
  have sc t i : 0<scale t i := Fin.addCases (motive:=fun i=>0<scale t i)
    (fun a=>by simpa only [scale,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>P t a) 0)
    (fun a=>by simp only [scale,Fin.addCases_right];grind only) i
  have g0 i : 0≤g i := Fin.addCases (motive:=fun i=>0≤g i)
    (fun a=>by simpa only [g,Fin.addCases_left] using (pk a).weight0)
    (fun a=>by simp only [g,Fin.addCases_right];grind only) i
  have gL i : RealConverges (fun t=>scale t i) (g i) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>scale t i) (g i))
    (fun a=>by simpa only [scale,g,Fin.addCases_left] using (pk a).weightL)
    (fun a=>by simpa only [scale,g,Fin.addCases_right] using limit_const (1:R)) i
  have pL i j : RealConverges (fun t=>scale t i*Proj t i j) (c i*x j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>scale t i*Proj t i j) (c i*x j)) ?_ ?_ i
    · intro a
      have V := eq (Fin.castAdd f a) j
      simp only [Fin.addCases_left] at V
      rw [←V]
      simpa only [scale,Proj,Fin.addCases_left] using (pk a).valL j
    · intro a
      have V := eq (Fin.natAdd 6 a) j
      simp only [Fin.addCases_right] at V
      rw [←V]
      simpa only [scale,Proj,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using L1 _ _ (hvF a j)
  have route := compact_rank_one_family_routes Raw Proj K scale g c x xp sc g0 cNZ gL pL rel
  have short (h : (∀ i j,i≠j→RealConverges (fun t=>dot (Raw t i) (Raw t j))
        (dot x x*(c i/g i)*(c j/g j))) ∨
      (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (Raw t i) (Raw t j)) h)) :
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+5:Nat):R))*(((f+5:Nat):R))-((f+5:Nat):R))-ε≤
      orderedTangentEnergy φ (T (ψ t)*T (ψ t)) (X (ψ t)) := by
    obtain ⟨r,ra,rf⟩ := disjoint_dependent_group_retraction (fun _ : Fin 6=>1) (by decide) A F dis
      (fun i j k=>Ne.symm (fd k i j)) (fun _ _ h=>fi h)
    let Src : Fin (6+f)→Fin 2→CentroidBlock m := fun i=>Fin.addCases (motive:=fun _=>Fin 2→CentroidBlock m) A (fun j _=>F j) i
    let singleton : Fin 2→R := fun i=>if i=0 then 1 else 0
    let wt : Nat→Fin (6+f)→Fin 2→R := fun t i=>Fin.addCases (motive:=fun _=>Fin 2→R) (fun i=>(pk i).α t) (fun _=>singleton) i
    have rr i j : r (Src i j)=i := Fin.addCases (motive:=fun i=>r (Src i j)=i)
      (fun i=>by simpa only [Src,Fin.addCases_left] using ra i j) (fun i=>by simpa only [Src,Fin.addCases_right] using rf i) i
    have sm i j : Src i j∈centroidBlocks C := Fin.addCases (motive:=fun i=>Src i j∈centroidBlocks C)
      (fun i=>by simpa only [Src,Fin.addCases_left] using am i j) (fun i=>by simpa only [Src,Fin.addCases_right] using fm i) i
    have wt0 t i j : 0≤wt t i j := Fin.addCases (motive:=fun i=>0≤wt t i j)
      (fun i=>by simpa only [wt,Fin.addCases_left] using le_of_lt ((pk i).ap t j))
      (fun i=>by simp only [wt,Fin.addCases_right,singleton];split <;> grind only) i
    have wt1 t i : finSum (wt t i)=1 := Fin.addCases (motive:=fun i=>finSum (wt t i)=1)
      (fun i=>by simpa only [wt,Fin.addCases_left] using (pk i).am t)
      (fun i=>by simpa only [wt,Fin.addCases_right,singleton] using AwgnFieldProjection.finSum_single (fun _ : Fin 2=>(1:R)) 0) i
    have E t i : coordinates (fun j=>centroidCodeScaled (fun t=>X (ψ t)) (fun t=>T (ψ t)) t (Src i j)) (wt t i)=Raw t i := by
      refine Fin.addCases (motive:=fun i=>coordinates
        (fun j=>centroidCodeScaled (fun t=>X (ψ t)) (fun t=>T (ψ t)) t (Src i j)) (wt t i)=Raw t i) ?_ ?_ i
      · intro a;simp only [Src,wt,Raw,Fin.addCases_left];rfl
      · intro a;simp only [Src,wt,Raw,Fin.addCases_right]
        funext j
        change finSum (fun k=>singleton k*z (ψ t) (F a) j)=z (ψ t) (F a) j
        have E : (fun k=>singleton k*z (ψ t) (F a) j)=(fun k=>if k=0 then z (ψ t) (F a) j else 0) := by
          funext k;unfold singleton;split <;> grind only
        rw [E,AwgnFieldProjection.finSum_single]
    apply compact_line_at_most_one_divergence_energy (k:=f+5) (by decide : 0<2) (by omega) (by omega)
      C hfull reg ho (fun t=>X (ψ t)) (fun i j=>L1 _ _ (hX i j)) (fun t=>T (ψ t)) Src r rr sm wt wt0 wt1
      K (dot x x) (le_of_lt xp) (fun i=>c i/g i) φ φ0 φ1
    · simpa only [E] using (fun i j ne=>(rel i j ne).1)
    · simpa only [E] using h
  rcases route with h|h|⟨i,j,ij,iz,jz,cij,last⟩
  · exact ⟨ψ,ψs,short (Or.inl h.2)⟩
  · obtain ⟨b,_,_,h⟩ := h
    exact ⟨ψ,ψs,short (Or.inr ⟨b,h⟩)⟩
  · have recover (i : Fin (6+f)) (h : g i=0) : ∃ a,i=Fin.castAdd f a := by
      revert h
      refine Fin.addCases (motive:=fun i=>g i=0→∃ a,i=Fin.castAdd f a) (fun a _=>⟨a,rfl⟩) ?_ i
      intro a h
      have H : (1:R)=0 := by simpa only [g,Fin.addCases_right] using h
      grind only
    obtain ⟨a,ha⟩ := recover i iz
    obtain ⟨b,hb⟩ := recover j jz
    subst i;subst j
    have ab : a≠b := fun h=>ij (congrArg (Fin.castAdd f) h)
    let rest := spare_four_of_sixSevenResidual a b
    let Cx : Fin 4→Fin 2→CentroidBlock m := fun i=>A (rest i)
    have rI : Function.Injective rest := fun _ _ h=>spare_four_of_six_injectiveSevenResidual a b _ _ ab h
    have ra i : rest i≠a := (spare_four_of_six_validSevenResidual a b i ab).1
    have rb i : rest i≠b := (spare_four_of_six_validSevenResidual a b i ab).2
    have cd i j (ne : i≠j) x y : Cx i x≠Cx j y := dis _ _ (fun h=>ne (rI h)) _ _
    let C1 := fun k : Fin 6=>c (Fin.castAdd f k)
    have inject (i j : Fin 6) : Fin.castAdd f i=Fin.castAdd f j→i=j :=
      fun e=>Fin.ext (congrArg (fun u : Fin (6+f)=>u.val) e)
    have outside t i : Fin.natAdd 6 t≠Fin.castAdd f i := by
      intro H
      have h := congrArg (fun u : Fin (6+f)=>u.val) H
      change 6+t.val=i.val at h
      have _ := i.isLt
      omega
    have yc i j : y i j=0 := by
      have H := eq (Fin.natAdd 6 i) j
      simp only [Fin.addCases_right,(last _ (outside i a) (outside i b)).2,AwgnFieldToolkit.zero_mul] at H
      exact H
    have vk k j : (pk (rest k)).val j=0 := by
      have H := eq (Fin.castAdd f (rest k)) j
      simp only [Fin.addCases_left,(last _ (fun h=>ra k (inject _ _ h)) (fun h=>rb k (inject _ _ h))).2,
        AwgnFieldToolkit.zero_mul] at H
      exact H
    have wk k : 0<(pk (rest k)).weight := by simpa only [g,Fin.addCases_left] using
      (last _ (fun h=>ra k (inject _ _ h)) (fun h=>rb k (inject _ _ h))).1
    have cnon : ∃ j,c j≠0 := ⟨_,cNZ _ iz⟩
    obtain ⟨xn,xe⟩ := xN cnon
    have geom := physical_mixed_frame_limit_geometry W e0 Wl Z o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga frame
    have En i j : dot (e0 i) (E j)=0 := geom.2.1 _ (am j 0) _ (fun t=>inv (τ t) (A j 0))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (zv _ (am j 0)) i
    have span u (uW : ∀ i,dot (e0 i) u=0) (ea : dot (E a) u=0) (eb : dot (E b) u=0)
        (xx : dot x u=0) (ek : ∀ i j,dot (val (Cx i j)) u=0) : u=(fun _=>0) := by
      apply six_heavy_with_transverse_probe_spanSevenResidual e0 geom.1 E EI En x xp xn xe u uW ?_ xx
      intro i
      rcases spare_four_of_six_coversSevenResidual a b i ab with ha|hb|⟨j,hj⟩
      · rwa [ha]
      · rwa [hb]
      · rw [hj];exact ek j 0
    have AB := (show Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) (A a) (A b)) from by
      intro i j
      refine Fin.addCases ?_ (fun i=>?_) i
      · intro i
        refine Fin.addCases ?_ (fun j=>?_) j
        · intro j H
          simp only [Fin.addCases_left] at H
          exact congrArg (Fin.castAdd 2) (AI a H)
        · intro H
          simp only [Fin.addCases_left,Fin.addCases_right] at H
          exact False.elim (dis a b ab _ _ H)
      · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
        · intro H
          simp only [Fin.addCases_left,Fin.addCases_right] at H
          exact False.elim (dis b a (Ne.symm ab) _ _ H)
        · intro H
          simp only [Fin.addCases_right] at H
          exact congrArg (Fin.natAdd 2) (AI b H))
    let Fσ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈centroidBlocks C) s' K H Q Sa Ga σ ss frame
    let Lσ := fun (Y : Nat→R) (z : R) (h : RealConverges Y z)=>limit_along_strict_steps Y z h σ ss
    let pka := (pk a).rebase id (fun t=>Nat.lt_succ_self t)
    let pkb := (pk b).rebase id (fun t=>Nat.lt_succ_self t)
    let pkk := fun k=>(pk (rest k)).rebase id (fun t=>Nat.lt_succ_self t)
    obtain ⟨δ,ds,θ,θ0,θ1,edges⟩ := antipodal_pair_family_double_divergence_merge_sevenResidual (fun t=>W (σ t)) e0
      (fun i j=>Lσ _ _ (Wl i j)) (fun t=>z (ψ t)) o (fun D=>D∈centroidBlocks C)
      (fun t=>s (ψ t)) K H Q Sa Ga hk0 (fun t=>inverse_positive_of_positive _ (ht _)) Fσ
      (A a) (A b) Cx (am a) (am b) (fun i=>am (rest i)) AB
      (fun i=>dis _ _ (ra i)) (fun i=>dis _ _ (rb i)) cd val ω (fun i=>az (rest i))
      pka pkb pkk F fm (fun i=>fd i a) (fun i=>fd i b) (fun i j=>fd i (rest j))
      (fun i j=>by simpa only [yc] using L1 _ _ (hvF i j))
      (cA a) (cA b) (cp a) (cp b) (opp a) (opp b) (fun i=>l (rest i)) (fun i=>lp (rest i)) (fun i=>lz (rest i)) x (C1 a) (C1 b) xp cij
      (by simpa only [pka,PairCoveringCompactOnUniversalResidual.rebase,g,Fin.addCases_left] using iz)
      (by simpa only [pkb,PairCoveringCompactOnUniversalResidual.rebase,g,Fin.addCases_left] using jz) wk
      (fun j=>by simpa only [pka,PairCoveringCompactOnUniversalResidual.rebase,C1,Fin.addCases_left] using eq (Fin.castAdd f a) j)
      (fun j=>by simpa only [pkb,PairCoveringCompactOnUniversalResidual.rebase,C1,Fin.addCases_left] using eq (Fin.castAdd f b) j) vk
      (pos a) (pos b) (orth a b ab) (xe a) (xe b) span
      (fun D dh=>Lσ _ _ (zl D dh)) (fun D dh j=>Lσ _ _ (zv D dh j))
    let χ := fun t=>ψ (δ t)
    have χs := strict_steps_compose_sequences ψ δ ψs ds
    let Src : Fin 4→CentroidBlock m := fun i=>Fin.addCases (motive:=fun _=>CentroidBlock m) (A a) (A b) i
    have am' i : Src i∈centroidBlocks C := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>Src i∈centroidBlocks C)
      (fun i=>by simpa only [Src,Fin.addCases_left] using am a i) (fun i=>by simpa only [Src,Fin.addCases_right] using am b i) i
    have dis' i j u : Src i≠Cx j u := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>Src i≠Cx j u)
      (fun i=>by simpa only [Src,Cx,Fin.addCases_left] using dis a (rest j) (Ne.symm (ra j)) i u)
      (fun i=>by simpa only [Src,Cx,Fin.addCases_right] using dis b (rest j) (Ne.symm (rb j)) i u) i
    have fd' i j : Src i≠F j := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>Src i≠F j)
      (fun i=>by simpa only [Src,Fin.addCases_left] using Ne.symm (fd j a i))
      (fun i=>by simpa only [Src,Fin.addCases_right] using Ne.symm (fd j b i)) i
    have energy := mixed_first_four_atom_antipodal_family_energy C hfull reg ho (fun t=>X (χ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t)) Src Cx F am' (fun i=>am (rest i)) fm
      dis' fd' (fun i j u=>Ne.symm (fd u (rest i) j)) cd fi θ (fun t i=>(pk (rest i)).α (δ t))
      θ0 θ1 (fun t i j=>le_of_lt ((pk (rest i)).ap _ _)) (fun t i=>(pk (rest i)).am _) φ φ0 φ1 edges
    exact ⟨χ,χs,by simpa only [show (4+f)+1=f+5 by omega] using energy⟩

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
