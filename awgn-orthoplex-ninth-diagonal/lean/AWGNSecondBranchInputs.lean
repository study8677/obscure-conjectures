import AWGNExpandedEnergyCertificate
import AWGNPhysicalTransverseBound

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites gathered CoordinateIndependent orthogBlocks dot codeGram finSum coordinates)
local notation "R" => RatCompletion

theorem cofinite_list_inputs {a : Type} (L : List a) (p : Nat→a→Prop)
    (h : ∀ v∈L,∃ N,∀ t,N≤t→p t v) : ∃ N,∀ t,N≤t→∀ v∈L,p t v := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨A,hA⟩ := h i List.mem_cons_self
    obtain ⟨B,hB⟩ := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    refine ⟨A+B,fun t ht j hj=>?_⟩
    rcases List.mem_cons.mp hj with eq|mem
    · subst j; exact hA t (by omega)
    · exact hB t (by omega) j mem

theorem eventual_regular_projection_error {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hn : O.flatten.Nodup)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax)
    (ε : R) (hε : 0<ε) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    ∃ N,∀ t,N≤t→∀ i j,i∈C.singularOrigins.flatten→j∈C.singularOrigins.flatten→i≠j→
      s t*dot (Y t i) (Y t j)-ε≤s t*dot (X t i) (X t j) := by
  intro W Y
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) := fun i=>hX _
  have hiW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hReg := (List.nodup_append.mp (List.nodup_append.mp (C.origin_partition.nodup hn)).1).1
  have hinj : ∀ i j,C.regularOrigins.orderedIx i=C.regularOrigins.orderedIx j→i=j := by
    apply injective_ofFn_nodup
    rw [C.regularOrigins.orderedIx_list]
    exact hReg
  have orth i (hi : i∈C.singularOrigins.flatten) j : dot (W0 j) (V i)=0 :=
    singular_original_orthogonal_regular C ho i hi j
  have regNe i (hi : i∈C.singularOrigins.flatten) j : C.regularOrigins.orderedIx j≠i := by
    intro e
    have H := orth i hi j
    change dot (V (C.regularOrigins.orderedIx j)) (V i)=0 at H
    rw [e,hu] at H
    grind
  apply cofinite_all_coordinates
  intro i
  apply cofinite_all_coordinates
  intro j
  by_cases H : i∈C.singularOrigins.flatten ∧ j∈C.singularOrigins.flatten ∧ i≠j
  · obtain ⟨hi,hj,hij⟩ := H
    have Hx z (hz : z∈C.singularOrigins.flatten) a :
        RealConverges (fun t=>dot (W t a) (X t z)) 0 := by
      rw [←orth z hz a]
      exact limit_dot _ _ _ _ (hW a) (hX z)
    have E := moving_projection_error_vanishes W W0 (fun t=>X t i) (fun t=>X t j)
      s Cmax hiW hW (fun a b h=>hz _ _ (fun e=>h (hinj _ _ e)))
      (Hx i hi) (Hx j hj) hC hs (fun t a b h=>hOff t _ _ (fun e=>h (hinj _ _ e)))
      (fun t a=>⟨hOff t _ _ (regNe i hi a),hOff t _ _ (regNe j hj a)⟩)
    obtain ⟨N,hN⟩ := E ε hε
    refine ⟨N,fun t ht _ _ _=>?_⟩
    have J := hN t ht
    change -ε≤s t*(dot (X t i) (X t j)-dot (Y t i) (Y t j)) at J
    grind
  · exact ⟨0,fun _ _ hi hj hej=>False.elim (H ⟨hi,hj,hej⟩)⟩

theorem centroid_pair_weights_eventual_cap {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (ho : L.Pairwise orthogBlocks) (ε : R) (hε : 0<ε) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    ∃ N,∀ t,N≤t→∀ A∈centroidBlocks C,∀ B∈centroidBlocks C,∀ i j,
      A.weight Y t i*B.weight Y t j≤1/4+ε := by
  intro W Y
  apply cofinite_list_inputs
  intro A hA
  apply cofinite_list_inputs
  intro B hB
  apply cofinite_all_coordinates
  intro i
  apply cofinite_all_coordinates
  intro j
  have h1 := (actual_centroid_limits C ho X hX A hA).1 i
  have h2 := (actual_centroid_limits C ho X hX B hB).1 j
  have H := limit_mul _ _ _ _ h1 h2
  obtain ⟨N,hN⟩ := H ε hε
  refine ⟨N,fun t ht=>?_⟩
  obtain ⟨a,ha⟩ := (centroid_block_limit_data C A hA).1 i
  obtain ⟨b,hb⟩ := (centroid_block_limit_data C B hB).1 j
  have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
    (show A.q i≤1/2 by grind) (AwgnFieldToolkit.le_of_lt b)
  have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
    (show B.q j≤1/2 by grind) (show (0:R)≤1/2 by grind)
  have T := hN t ht
  change A.weight Y t i*B.weight Y t j-A.q i*B.q j<ε ∧ _ at T
  grind

theorem expanded_projected_score {m d : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R) (Y : Fin m→Fin d→R)
    (score v : Fin m→Fin m→R) (s : R) :
    ((expandWeightedTerms L bw score v).map (fun e=>e.term.weight*(s*dot (Y e.sites.1) (Y e.sites.2)))).foldr (·+·) 0=
      (L.map (fun e=>s*dot (coordinates (fun i=>Y (e.1.ix i)) (bw e.1))
        (coordinates (fun j=>Y (e.2.ix j)) (bw e.2)))).foldr (·+·) 0 := by
  rw [expanded_terms_sum]
  simp only [weighted_cross_dot_equals_centroid]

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
