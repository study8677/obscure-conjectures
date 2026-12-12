import AWGNTriangleStrictWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot dot_comm coordinates)

theorem weighted_selected_singular_energy {m d : Nat}
    (X : Fin m→Fin d→R) (s c : R) (hc : 0≤c)
    (blocks : List (CentroidBlock m))
    (hSites : (blocks.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (w : (B : CentroidBlock m)→Fin (B.n+1)→R)
    (h₀ : ∀ B∈blocks,∀ i,0≤w B i)
    (hm : ∀ B∈blocks,finSum (w B)=1)
    (hcap : ∀ B∈blocks,∀ C∈blocks,∀ i j,w B i*w C j≤c)
    (P : List (CentroidBlock m×CentroidBlock m)) (hP : NoMixedOrientation P)
    (hmem : ∀ e∈P,e.1∈blocks ∧ e.2∈blocks ∧ e.1≠e.2)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    let V := fun B : CentroidBlock m=>coordinates (fun i=>X (B.ix i)) (w B)
    2*(P.length:R)+2*(P.map (fun e=>s*dot (V e.1) (V e.2))).foldr (·+·) 0≤
      c*orderedTangentEnergy φ s X := by
  intro V
  let Q := bothOrientations P
  let val := fun i j=>φ (s*dot (X i) (X j))
  let terms := expandWeightedTerms Q w (fun i j=>s*dot (X i) (X j)) val
  have Qm : ∀ e∈Q,e.1∈blocks ∧ e.2∈blocks ∧ e.1≠e.2 :=
    both_orientations_mem_property P _ hmem
      (fun _ ⟨A,B,C⟩=>⟨B,A,Ne.symm C⟩)
  have Qn : Q.Nodup := both_orientations_nodup P hP (fun e em=>(hmem e em).2.2)
  have termN : (terms.map WeightedSiteTerm.sites).Nodup := by
    unfold terms
    rw [expanded_term_support]
    exact expanded_site_pairs_nodup blocks hSites Q Qn Qm
  have energy : AwgnSphere.values (terms.map WeightedSiteTerm.term)≤orderedTangentEnergy φ s X := by
    apply expanded_values_le_full terms val (fun i j=>φ0 _) termN
    intro e em
    obtain ⟨b,bm,be⟩ := List.mem_flatMap.mp em
    obtain ⟨i,j,E⟩ := block_site_terms_expand_member _ _ _ _ _ _ e be
    obtain ⟨A,B,C⟩ := Qm b bm
    rw [E]
    exact ⟨two_centroid_blocks_disjoint blocks hSites _ _ A B C i j,rfl⟩
  let f := fun e : CentroidBlock m×CentroidBlock m=>s*dot (V e.1) (V e.2)
  let u := fun e : CentroidBlock m×CentroidBlock m=>finSum
    (fun (i : Fin (e.1.n+1))=>finSum (fun (j : Fin (e.2.n+1))=>val (e.1.ix i) (e.2.ix j)))
  have fullval : AwgnSphere.values (terms.map WeightedSiteTerm.term)=(Q.map u).foldr (·+·) 0 := by
    unfold AwgnSphere.values terms
    rw [List.map_map,Function.comp_def,expanded_terms_sum]
  have lower e (em : e∈Q) : 1+f e≤c*u e := by
    obtain ⟨A,B,_⟩ := Qm e em
    exact weighted_singular_cross_tangent _ _ _ _ (h₀ _ A) (h₀ _ B) (hm _ A) (hm _ B)
      s c (hcap _ A _ B) φ φ0 φ1
  have L := le_fold_scores_by_terms Q (fun e=>1+f e) (fun e=>c*u e) 0
    (fun e em=>by have H:=lower e em;grind)
  have One : (Q.map (fun _=>(1:R))).foldr (·+·) 0=(Q.length:R) := by
    induction Q with
    | nil => rfl
    | cons a b ih =>
      simp only [List.map_cons,List.foldr_cons,List.length_cons,natr_add]
      grind
  have len : (Q.length:R)=2*(P.length:R) := by
    unfold Q bothOrientations
    rw [List.length_append,List.length_map,natr_add]
    grind
  have Sym : (Q.map f).foldr (·+·) 0=2*(P.map f).foldr (·+·) 0 :=
    both_orientations_sum P f (fun e=>by unfold f swapPair; dsimp only; rw [dot_comm])
  have E := PlanarAux.planar_fold_add Q (fun _=>1) f
  have Uscale := PlanarAux.planar_fold_scale Q u c
  rw [←E,One,len,Sym,Uscale,←fullval] at L
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left energy hc
  grind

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
