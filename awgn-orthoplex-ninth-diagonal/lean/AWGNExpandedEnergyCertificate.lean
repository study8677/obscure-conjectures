import AWGNWeightedBlockExpansion

namespace AwgnCompletion
open AwgnFieldProjection (finSum dot coordinates)
local notation "R" => RatCompletion
local notation "Term" => AwgnSphere.Term

noncomputable def expandWeightedTerms {m : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R)
    (score value : Fin m→Fin m→R) : List (WeightedSiteTerm m) :=
  L.flatMap (fun e=>blockSiteTerms e.1 e.2 (bw e.1) (bw e.2) score value)

theorem expanded_term_support {m : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R) (s v : Fin m→Fin m→R) :
    (expandWeightedTerms L bw s v).map WeightedSiteTerm.sites=expandedSitePairs L := by
  unfold expandWeightedTerms expandedSitePairs
  rw [List.map_flatMap]
  simp only [block_site_terms_support]

theorem expanded_terms_sum {m : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R) (s v : Fin m→Fin m→R)
    (f : WeightedSiteTerm m→R) :
    ((expandWeightedTerms L bw s v).map f).foldr (·+·) 0 =
      (L.map (fun e=>finSum (fun (i : Fin (e.1.n+1))=>finSum (fun (j : Fin (e.2.n+1))=>
        f ⟨(e.1.ix i,e.2.ix j),⟨bw e.1 i*bw e.2 j,s (e.1.ix i) (e.2.ix j),v (e.1.ix i) (e.2.ix j)⟩⟩)))).foldr (·+·) 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have E : expandWeightedTerms (e::L) bw s v =
        blockSiteTerms e.1 e.2 (bw e.1) (bw e.2) s v++expandWeightedTerms L bw s v := rfl
    rw [E,List.map_append,fold_add_append_real,block_site_terms_fold,ih]
    rfl

theorem expanded_weight_mass {m : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R) (s v : Fin m→Fin m→R)
    (h : ∀ B∈L,finSum (bw B.1)=1 ∧ finSum (bw B.2)=1) :
    AwgnSphere.weights ((expandWeightedTerms L bw s v).map WeightedSiteTerm.term)=(L.length:R) := by
  unfold AwgnSphere.weights
  rw [List.map_map,Function.comp_def,expanded_terms_sum]
  simp only [product_sum]
  have E : (L.map (fun e=>finSum (bw e.1)*finSum (bw e.2)))=List.ofFn (fun (_ : Fin L.length)=> (1:R)) := by
    rw [←list_get_map_index L]
    congr
    funext i
    obtain ⟨h1,h2⟩ := h (L.get i) (List.mem_iff_get.mpr ⟨i,rfl⟩)
    rw [h1,h2]
    grind
  rw [E]
  change finSum (fun (_ : Fin L.length)=> (1:R))=(L.length:R)
  rw [finSum_const_real]
  grind

theorem expanded_center_score {m d : Nat} (L : List (CentroidBlock m×CentroidBlock m))
    (bw : (B : CentroidBlock m)→Fin (B.n+1)→R) (Y : Fin m→Fin d→R) (v : Fin m→Fin m→R)
    (s : R) :
    AwgnSphere.scoreMass ((expandWeightedTerms L bw (fun i j=>s*dot (Y i) (Y j)) v).map WeightedSiteTerm.term)=
      (L.map (fun e=>s*dot (coordinates (fun i=>Y (e.1.ix i)) (bw e.1))
        (coordinates (fun j=>Y (e.2.ix j)) (bw e.2)))).foldr (·+·) 0 := by
  unfold AwgnSphere.scoreMass
  rw [List.map_map,Function.comp_def,expanded_terms_sum]
  simp only [weighted_cross_dot_equals_centroid]

theorem fold_list_weighted_error_transfer {m : Nat} (T : List (WeightedSiteTerm m))
    (proj : Fin m→Fin m→R) (ε : R)
    (h : ∀ e∈T,0≤e.term.weight ∧ proj e.sites.1 e.sites.2-ε≤e.term.score) :
    (T.map (fun e=>e.term.weight*proj e.sites.1 e.sites.2)).foldr (·+·) 0 -
      ε*AwgnSphere.weights (T.map WeightedSiteTerm.term)≤
        AwgnSphere.scoreMass (T.map WeightedSiteTerm.term) := by
  induction T with
  | nil => simp [AwgnSphere.weights,AwgnSphere.scoreMass,AwgnFieldToolkit.mul_zero] <;> grind
  | cons e T ih =>
    have H := h e List.mem_cons_self
    have J := ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))
    have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H.2 H.1
    simp only [List.map_cons,List.foldr_cons,AwgnSphere.weights,AwgnSphere.scoreMass] at J ⊢
    grind

theorem expanded_values_le_full {m : Nat} (T : List (WeightedSiteTerm m))
    (v : Fin m→Fin m→R) (hv : ∀ i j,0≤v i j)
    (hN : (T.map WeightedSiteTerm.sites).Nodup)
    (h : ∀ e∈T,e.sites.1≠e.sites.2 ∧ e.term.value=v e.sites.1 e.sites.2) :
    AwgnSphere.values (T.map WeightedSiteTerm.term)≤
      finSum (fun i=>finSum (fun j=>if i=j then 0 else v i j)) := by
  let f : (Fin m×Fin m)→R := fun e=>if e.1=e.2 then 0 else v e.1 e.2
  let L := List.ofFn (fun i : Fin m=>i)
  have mem e : e∈listCart L L := by
    apply List.mem_flatMap.mpr
    exact ⟨e.1,List.mem_ofFn.mpr ⟨e.1,rfl⟩,List.mem_map.mpr ⟨e.2,List.mem_ofFn.mpr ⟨e.2,rfl⟩,rfl⟩⟩
  have H : (T.map (AwgnSphere.Term.value ∘ WeightedSiteTerm.term))=
      (T.map WeightedSiteTerm.sites).map f := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    obtain ⟨N,E⟩ := h e he
    simp [f,N,E]
  unfold AwgnSphere.values
  rw [List.map_map,H]
  have K := fold_nodup_subset_le (T.map WeightedSiteTerm.sites) (listCart L L) f hN
    (fun i _=>mem i) (fun e _=>by
      unfold f
      split
      · exact AwgnFieldToolkit.le_refl
      · exact hv _ _)
  have EQ := cart_fin_sum (fun i : Fin m=>i) (fun j : Fin m=>j) (fun i j=>if i=j then 0 else v i j)
  change ((listCart L L).map f).foldr (·+·) 0=_ at EQ
  rwa [EQ] at K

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
