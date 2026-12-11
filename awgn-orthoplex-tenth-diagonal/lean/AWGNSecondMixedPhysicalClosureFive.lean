import AWGNSecondPhysicalResidualCloseFive
import AWGNActualMixedPairSingletonFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum coordinates IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)
open AwgnBisection (StrictSteps strict_steps_mono)

set_option maxHeartbeats 1900000 in
theorem actual_mixed_pair_singleton_lower_five {m n k : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i,B≠A i) (Fd : ∀ i j,F i≠A j) (FB : ∀ i,F i≠B)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rb : r B=0) (rf : ∀ i,r (F i)=i.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+5)→R) (f : Fin k→Fin (n+5)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0)
    (opp : dot (val (A 1)) (val (A 0))<0)
    (rel : ∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*val (A 0) j+b*val (A 1) j=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((k-2:Nat):R)*((k-2:Nat):R)-((k-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply eventual_lower_via_subsequence
  intro δ dδ
  let Xd := fun t=>X (δ t)
  let Td := fun t=>T (δ t)
  have bd (x : Nat→R) (l : R) (h : RealConverges x l) :=
    limit_along_strict_steps x l h δ dδ
  have XDl i j := bd _ _ (hX i j)
  obtain ⟨J,σ,sσ,decision⟩ := actual_mixed_pair_singleton_subsequence_five C hfull reg ho Xd XDl Td A B F Bd Fd FB
    am bm fm r ra rf rank K hk0 (fun t=>ht (δ t)) (divergence_along_strict_steps T hT δ dδ)
    (fun t=>cap (δ t)) (fun t=>w (δ t)) ω val f (fun t=>w0 (δ t))
    (fun D Dg=>bd _ _ (wl D Dg)) (fun D Dg j=>bd _ _ (vl D Dg j)) mass az bz opp rel
    (fun i j=>bd _ _ (hvF i j)) φ φ0 φ1
  rcases decision with Branch|⟨W,owner,H,Q,S,G,frame,res⟩
  · exact ⟨fun t=>σ t+J,Branch⟩
  · let Xj := fun t=>Xd (t+J)
    let Tj := fun t=>Td (t+J)
    let Z := centroidCodeScaled Xj Tj
    let s := fun t=>(1:R)/Tj t
    let JL (x : Nat→R) (l : R) (h : RealConverges x l) := convergence_after_common_tail _ _ (bd _ _ h) J
    let U := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    have invData (D : CentroidBlock m) (Dg : D∈centroidBlocks C) :
        RealConverges (fun t=>U t D) (ω D) ∧
        ∀ j,RealConverges (fun t=>U t D*Z t D j) (val D j) :=
      inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w (δ (t+J)) D) 0 _ _
        (fun t=>w0 (δ (t+J)) D) (JL _ _ (wl D Dg)) (fun j=>JL _ _ (vl D Dg j)) (mass D Dg)
    obtain ⟨pa,pb,pap,pbp,relp⟩ := rel
    let c := pa/pb
    have cp : 0<c := by
      have Eq : c*pb=pa := AwgnFieldToolkit.div_mul_cancel (b:=pb) (by grind only)
      by_cases H : 0<c
      · exact H
      · have P := mul_nonneg (show 0≤-c by grind only) (le_of_lt pbp)
        grind only
    have pair j : val (A 1) j= -(c*val (A 0) j) := by
      have E : c*pb=pa := AwgnFieldToolkit.div_mul_cancel (by grind only)
      have H := relp j
      by_cases Z : val (A 1) j= -(c*val (A 0) j)
      · exact Z
      · by_cases L : 0<val (A 1) j+c*val (A 0) j
        · have D := AwgnFieldToolkit.mul_pos pbp L
          grind only
        · have D := AwgnFieldToolkit.mul_pos pbp (show 0< -(val (A 1) j+c*val (A 0) j) by grind only)
          grind only
    have ppos i : 0<dot (val (A i)) (val (A i)) := by
      apply centroid_heavy_self_positive _
      have H := mass (A i) (am i)
      rwa [az,AwgnFieldToolkit.zero_add] at H
    have qpos : 0<dot (val B) (val B) := by
      apply centroid_heavy_self_positive _
      have H := mass B bm
      rwa [bz,AwgnFieldToolkit.zero_add] at H
    have frameCopy := frame
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,capZ⟩ := frameCopy
    have capR t D E (Dg : D∈centroidBlocks C) (Eg : E∈centroidBlocks C) (h : D≠E) :
        dot (Z t D) (Z t E)≤K := capZ t D E Dg Eg h
    have AtoB i : dot (val (A i)) (val B)≤0 := by
      have hA := JL _ _ (wl (A i) (am i))
      rw [az] at hA
      have hB := JL _ _ (wl B bm)
      rw [bz] at hB
      have H := limit_mul _ _ _ _ hA hB
      rw [AwgnFieldToolkit.zero_mul] at H
      have T := limit_mul _ _ _ _ H (limit_const K)
      rw [AwgnFieldToolkit.zero_mul] at T
      apply limit_preserves_le _ _ _ _ (limit_dot _ _ _ _ (fun j=>JL _ _ (vl _ (am i) j))
        (fun j=>JL _ _ (vl _ bm j))) T
      refine ⟨0,fun t _=>?_⟩
      rw [dot_scale_left_real,dot_scale_right_real]
      have Y := mul_le_mul_of_nonneg_left (capR t _ _ (am i) bm (Ne.symm (Bd i)))
        (mul_nonneg (w0 (δ (t+J)) (A i)) (w0 (δ (t+J)) B))
      rw [← Lean.Grind.Semiring.mul_assoc]
      exact Y
    have AtoF i j : dot (val (A i)) (f j)≤0 := by
      have hA := JL _ _ (wl (A i) (am i))
      rw [az] at hA
      have T := limit_mul _ _ _ _ hA (limit_const K)
      rw [AwgnFieldToolkit.zero_mul] at T
      apply limit_preserves_le _ _ _ _ (limit_dot _ _ _ _ (fun j=>JL _ _ (vl _ (am i) j))
        (fun i=>JL _ _ (hvF j i))) T
      refine ⟨0,fun t _=>?_⟩
      rw [dot_scale_left_real]
      exact mul_le_mul_of_nonneg_left (capR t _ _ (am i) (fm j) (Ne.symm (Fd j i))) (w0 (δ (t+J)) (A i))
    have orth x (h : ∀ i,dot (val (A i)) x≤0) : dot (val (A 0)) x=0 := by
      have B : val (A 1)=(fun j=>(-c)*val (A 0) j) := by funext j;rw [pair];grind only
      have H0 := h 0
      have H1 := h 1
      rw [B,dot_scale_left_real] at H1
      by_cases D : dot (val (A 0)) x=0
      · exact D
      · have P := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (val (A 0)) x) by grind only)
        grind only
    obtain ⟨ξ,hξ,γ,γ0,γ1,edges⟩ := physical_second_balance_resolves_opposition_five W Z owner
      (fun D=>D∈centroidBlocks C) A B F am bm fm Bd Fd FB s K H Q S G frame
      (fun t=>inverse_positive_of_positive _ (ht (δ (t+J)))) val ω f c cp pair (ppos 0) qpos
      (orth _ AtoB) (fun i=>orth _ (fun j=>AtoF j i)) σ sσ res (fun D Dg=>(invData D Dg).1)
      (fun D Dg=>(invData D Dg).2) (fun i j=>JL _ _ (hvF i j))
    let τ := fun t=>σ (ξ t)+J
    let τs : StrictSteps τ := fun t=>by
      have Q := strict_steps_mono σ sσ (ξ t+1) (ξ (t+1)) (hξ t)
      exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le (sσ (ξ t)) Q) J
    let src : Fin 3→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) (m:=2) (n:=1) A (fun _=>B)
    have sg i : src i∈centroidBlocks C := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [src,Fin.addCases_left] using am i
      · simpa only [src,Fin.addCases_right] using bm
    have sr i : r (src i)=0 := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [src,Fin.addCases_left] using ra i
      · simpa only [src,Fin.addCases_right] using rb
    exact ⟨τ,target_macro_limit_edges_energy (n:=k) (h:=2) C hfull reg ho (fun t=>Xd (τ t))
      (fun i j=>limit_along_strict_steps _ _ (XDl i j) τ τs) (fun t=>Td (τ t))
      src F sg fm r sr rf γ γ0 γ1 φ φ0 φ1 edges⟩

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
