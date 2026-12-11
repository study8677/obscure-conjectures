import AWGNSecondBranchInputs
import AWGNPhysicalRankOneSelected

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites orthogBlocks ConnectedUnitBlock finSum dot coordinates)
local notation "R" => RatCompletion

theorem natr_add (a b : Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  change ofRat ((a+b:Nat):Rat)=ofRat (a:Rat)+ofRat (b:Rat)
  rw [←ofRat_add]
  congr 1
  push_cast
  rfl

theorem natr_mul (a b : Nat) : ((a*b:Nat):R)=(a:R)*(b:R) := by
  change ofRat ((a*b:Nat):Rat)=ofRat (a:Rat)*ofRat (b:Rat)
  rw [←ofRat_mul]
  congr 1
  push_cast
  rfl

set_option maxHeartbeats 1200000 in
theorem physical_rank_one_ordered_energy {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hL : countSites L=d+k) (hr : C.singularCount=k+1) (hk : 1<k)
    (ho : L.Pairwise orthogBlocks) (hu : ∀ i,dot (V i) (V i)=1)
    (hn : O.flatten.Nodup) (hConn : ∀ b∈L,ConnectedUnitBlock b)
    (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax) (hd : DivergesPositively s)
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤
      finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s t*dot (X t i) (X t j)))) := by
  let W := fun t i=>X t (C.regularOrigins.orderedIx i)
  let Y := fun t i=>movingResidual W (fun t=>X t i) t
  let blocks := centroidBlocks C
  let M : R := (k:R)*(k:R)-(k:R)
  let K : R := 4*M
  let score := fun t i j=>s t*dot (X t i) (X t j)
  let proj := fun t i j=>s t*dot (Y t i) (Y t j)
  let value := fun t i j=>φ (score t i j)
  let E := fun t=>finSum (fun i=>finSum (fun j=>if i=j then 0 else value t i j))
  have hkR : (1:R)<(k:R) := by
    change ofRat 1 < ofRat (k:Rat)
    apply (rat_lt_iff 1 (k:Rat)).mpr
    exact_mod_cast hk
  have hm0 : 0<M := by
    have H := AwgnFieldToolkit.mul_pos (show 0<(k:R) by grind) (show 0<(k:R)-1 by grind)
    dsimp [M]
    grind
  have hK : 0<K := by dsimp [K];grind
  have hE t : 0≤E t := AwgnFieldProjection.finSum_nonneg _ (fun i=>
    AwgnFieldProjection.finSum_nonneg _ (fun j=>by
      split
      · exact AwgnFieldToolkit.le_refl
      · exact hφ0 _))
  have hSites : (blocks.flatMap (fun B=>List.ofFn B.ix)).Nodup := by
    rw [centroid_blocks_indices]
    exact AwgnFieldProjection.origin_flatten_nodup C.singularOrigins hu
      (fun b hb=>hConn b (C.singular_whole_subset hb)) (C.split_orthogonality ho).2.1
  obtain ⟨floor,hfloor,Nf,hNf⟩ := centroid_weight_common_floor C X hX ho
  apply AwgnSphere.eventual_raw_energy_certificate E K M hK hm0 hE
  intro δ hδ
  let ε := δ/(2*(M+2))
  let ρ := δ/(2*K)
  have hε : 0<ε := by
    have E := AwgnFieldToolkit.div_mul_cancel (a:=δ) (b:=2*(M+2)) (by grind)
    have H := AwgnFieldToolkit.mul_pos hδ (inverse_positive_of_positive (2*(M+2)) (by grind))
    dsimp [ε]
    grind
  have hρ : 0<ρ := by
    have H := AwgnFieldToolkit.mul_pos hδ (inverse_positive_of_positive (2*K) (by grind))
    dsimp [ρ]
    grind
  have εE : ε*(2*(M+2))=δ := AwgnFieldToolkit.div_mul_cancel (by grind)
  have ρE : ρ*(2*K)=δ := AwgnFieldToolkit.div_mul_cancel (by grind)
  obtain ⟨Np,hNp⟩ := physical_rank_one_selected_scores C hL hr (by omega) ho hu hn hConn hz
    X hX s Cmax hC hs hOff hd ε hε
  obtain ⟨Nerr,hNe⟩ := eventual_regular_projection_error C ho hu hz hn X hX s Cmax hC hs hOff ε hε
  obtain ⟨Nb,hNb⟩ := centroid_pair_weights_eventual_cap C X hX ho ρ hρ
  refine ⟨Nf+Np+Nerr+Nb,fun t ht=>?_⟩
  obtain ⟨p,hp,hm,hUni,hSum⟩ := hNp t (by omega)
  let P := bothOrientations p
  let bw := fun (B : CentroidBlock m)=>B.weight Y t
  let T := expandWeightedTerms P bw (score t) (value t)
  let cap : R := 1/4+ρ
  have hP : ∀ e∈P,e.1∈blocks ∧ e.2∈blocks ∧ e.1≠e.2 :=
    both_orientations_mem_property p _ hm (fun _ ⟨a,b,c⟩=>⟨b,a,Ne.symm c⟩)
  have Pn : P.Nodup := both_orientations_nodup p hUni (fun e he=>(hm e he).2.2)
  have hCount : (P.length:R)=M := by
    have H : P.length+k=k*k := by
      unfold P bothOrientations
      simp only [List.length_append,List.length_map]
      omega
    have J := congrArg (fun n : Nat=>(n:R)) H
    rw [natr_add,natr_mul] at J
    dsimp [M]
    grind
  have hWeight B : finSum (bw B)=1 := (moving_affine_centroid_weights (B.points Y) t).1
  have mass : AwgnSphere.weights (T.map WeightedSiteTerm.term)=M :=
    (expanded_weight_mass P bw _ _ (fun e _=>⟨hWeight e.1,hWeight e.2⟩)).trans hCount
  have sizeCap : cap*K≤AwgnSphere.weights (T.map WeightedSiteTerm.term)+δ := by
    rw [mass]
    dsimp [cap,K] at *
    grind
  have parts e (he : e∈T) : ∃ A B,
      A∈blocks ∧ B∈blocks ∧ A≠B ∧ ∃ i j,
        e=⟨(A.ix i,B.ix j),⟨bw A i*bw B j,score t (A.ix i) (B.ix j),value t (A.ix i) (B.ix j)⟩⟩ := by
    obtain ⟨b,hb,H⟩ := List.mem_flatMap.mp he
    obtain ⟨i,j,J⟩ := block_site_terms_expand_member _ _ _ _ _ _ e H
    have P := hP b hb
    exact ⟨b.1,b.2,P.1,P.2.1,P.2.2,i,j,J⟩
  have hTerm : ∀ a∈T.map WeightedSiteTerm.term,
      0≤a.weight ∧ a.weight≤cap ∧ 0≤a.value ∧ 1+a.score≤a.value := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨A,B,hA,hB,_,i,j,rfl⟩ := parts e he
    have wA : 0≤bw A i := by have J := hNf t (by omega) A hA i;grind
    have wB : 0≤bw B j := by have J := hNf t (by omega) B hB j;grind
    exact ⟨AwgnFieldToolkit.mul_nonneg wA wB,hNb t (by omega) A hA B hB i j,hφ0 _,hφ1 _⟩
  have projectError : ∀ e∈T,0≤e.term.weight ∧
      proj t e.sites.1 e.sites.2-ε≤e.term.score := by
    intro e he
    obtain ⟨A,B,hA,hB,hAB,i,j,rfl⟩ := parts e he
    have wA : 0≤bw A i := by have J := hNf t (by omega) A hA i;grind
    have wB : 0≤bw B j := by have J := hNf t (by omega) B hB j;grind
    refine ⟨AwgnFieldToolkit.mul_nonneg wA wB,hNe t (by omega) _ _
      (centroid_block_sites_singular C A hA i) (centroid_block_sites_singular C B hB j) ?_⟩
    exact two_centroid_blocks_disjoint blocks hSites A B hA hB hAB i j
  have transfer := fold_list_weighted_error_transfer T (proj t) ε projectError
  have projScore : (T.map (fun e=>e.term.weight*proj t e.sites.1 e.sites.2)).foldr (·+·) 0 =
      2*(p.map (fun e=>s t*dot (e.1.center Y t) (e.2.center Y t))).foldr (·+·) 0 := by
    have H := expanded_projected_score P bw (Y t) (score t) (value t) (s t)
    change (T.map (fun e=>e.term.weight*proj t e.sites.1 e.sites.2)).foldr (·+·) 0=_
    rw [H]
    have Ql := both_orientations_sum p (fun b=>s t*dot (b.1.center Y t) (b.2.center Y t))
      (fun e=>by unfold swapPair;dsimp only;rw [AwgnFieldProjection.dot_comm (e.2.center Y t)])
    have Eq (A : CentroidBlock m) : coordinates (fun i=>Y t (A.ix i)) (bw A)=A.center Y t :=
      (moving_affine_centroid_weights (A.points Y) t).2
    simp only [Eq]
    exact Ql
  have scoreBound : -δ≤AwgnSphere.scoreMass (T.map WeightedSiteTerm.term) := by
    rw [projScore,mass] at transfer
    grind
  have hVal : AwgnSphere.values (T.map WeightedSiteTerm.term)≤E t := by
    have hN : (T.map WeightedSiteTerm.sites).Nodup := by
      unfold T
      rw [expanded_term_support]
      exact expanded_site_pairs_nodup blocks hSites P Pn hP
    apply expanded_values_le_full T (value t) (fun _ _=>hφ0 _) hN
    intro e he
    obtain ⟨A,B,hA,hB,hAB,i,j,rfl⟩ := parts e he
    exact ⟨two_centroid_blocks_disjoint blocks hSites A B hA hB hAB i j,rfl⟩
  exact ⟨T.map WeightedSiteTerm.term,cap,by dsimp [cap];grind,sizeCap,by rw [mass];exact AwgnFieldToolkit.le_refl,
    hTerm,scoreBound,hVal⟩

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
