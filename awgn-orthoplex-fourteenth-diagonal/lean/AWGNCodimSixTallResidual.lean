import AWGNCodimFiveTallCensus
import AWGNSeventhStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem codim_six_tall_residual {m : Nat} {X : Fin m→Fin 6→R} {L}
    {O : OriginData X L} (C : IndexedRank X O) (ho : L.Pairwise orthogBlocks)
    (hp : ∀ D∈L,0<D.count)
    (notSpanning : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+6=countSites L ∧ 7≤countSites L)) :
    countSites L≤10 ∨
      (countSites L=11 ∧ C.singularCount=5 ∧ ∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧
        ∀ B∈C.singularBlocks,B.count=2) := by
  have low := singular_block_at_least_two C
  have s := C.split_cardinalities.2
  have len := C.anchor_count.2
  have q := count_sites_constant_lower C.singularBlocks low
  obtain ⟨kept,S,vi,part⟩ := C.kept_summary
  have d := pairwise_orthogonal_blocks_dimension C.keptBlocks vi (C.kept_orthogonal ho)
  have p D (h : D∈C.regularBlocks) : 0<D.count :=
    hp D (C.whole_reorder.symm.subset (List.mem_append_left _ h))
  by_cases lo : countSites L≤10
  · exact Or.inl lo
  have hmax : countSites L≤12 := by omega
  by_cases h12 : countSites L=12
  · have r0 : countSites C.regularBlocks=0 := by omega
    have R0 := regular_empty_of_zero_sites C.regularBlocks p r0
    exact False.elim (notSpanning ⟨R0,by omega,by omega⟩)
  have h11 : countSites L=11 := by omega
  have S5 : C.singularCount=5 := by omega
  have pr : countSites C.regularBlocks≤1 := by omega
  have nz : countSites C.regularBlocks≠0 := by
    intro z
    exact notSpanning ⟨regular_empty_of_zero_sites C.regularBlocks p z,by omega,by omega⟩
  have R1 : countSites C.regularBlocks=1 := by omega
  have pairs : ∀ B∈C.singularBlocks,B.count=2 :=
    count_sites_constant_eq C.singularBlocks low (by omega)
  obtain ⟨D,hD,cD⟩ : ∃ D,C.regularBlocks=[D] ∧ D.count=1 := by
    cases e : C.regularBlocks with
    | nil => simp [e,countSites] at R1
    | cons D tail =>
      have Dp := p D (e ▸ List.mem_cons_self)
      have TZ : countSites tail=0 := by simp only [e,countSites] at R1;omega
      have TE : tail=[] := regular_empty_of_zero_sites tail (fun x hx=>p x (e ▸ List.mem_cons_of_mem _ hx)) TZ
      have Eq : C.regularBlocks=[D] := by simpa only [TE] using e
      refine ⟨D,by simp only [TE],?_⟩
      simpa only [Eq,countSites,Nat.add_zero] using R1
  exact Or.inr ⟨h11,S5,D,hD,cD,pairs⟩


/-- At height ten the only nonspanning all-singular profile is five pairs.
In the two other profiles the retained rank is six. -/
theorem codim_six_height_ten_residual {m : Nat} {X : Fin m→Fin 6→R} {L}
    {O : OriginData X L} (C : IndexedRank X O) (ho : L.Pairwise orthogBlocks)
    (hp : ∀ D∈L,0<D.count) (ht : countSites L=10)
    (notSpanning : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+6=countSites L ∧ 7≤countSites L)) :
    (C.singularCount=5 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
    (C.singularCount=4 ∧ countSites C.regularBlocks=2 ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
    (C.singularCount=4 ∧ ∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧
      ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2) := by
  have low := singular_block_at_least_two C
  have s := C.split_cardinalities.2
  have len := C.anchor_count.2
  have q := count_sites_constant_lower C.singularBlocks low
  obtain ⟨kept,S,vi,part⟩ := C.kept_summary
  have d := pairwise_orthogonal_blocks_dimension C.keptBlocks vi (C.kept_orthogonal ho)
  have p D (h : D∈C.regularBlocks) : 0<D.count :=
    hp D (C.whole_reorder.symm.subset (List.mem_append_left _ h))
  by_cases z : C.singularCount=5
  · have rz : countSites C.regularBlocks=0 := by omega
    exact Or.inl ⟨z,regular_empty_of_zero_sites C.regularBlocks p rz,
      count_sites_constant_eq C.singularBlocks low (by omega)⟩
  have S4 : C.singularCount=4 := by omega
  have nz : countSites C.regularBlocks≠0 := by
    intro zero
    exact notSpanning ⟨regular_empty_of_zero_sites C.regularBlocks p zero,by omega,by omega⟩
  by_cases R2 : countSites C.regularBlocks=2
  · exact Or.inr (Or.inl ⟨S4,R2,count_sites_constant_eq C.singularBlocks low (by omega)⟩)
  have R1 : countSites C.regularBlocks=1 := by omega
  have tri := component_one_excess C.singularBlocks low (by omega)
  obtain ⟨D,hD,cD⟩ : ∃ D,C.regularBlocks=[D] ∧ D.count=1 := by
    cases e : C.regularBlocks with
    | nil => simp [e,countSites] at R1
    | cons D tail =>
      have Dp := p D (e ▸ List.mem_cons_self)
      have TZ : countSites tail=0 := by simp only [e,countSites] at R1;omega
      have TE : tail=[] := regular_empty_of_zero_sites tail (fun x hx=>p x (e ▸ List.mem_cons_of_mem _ hx)) TZ
      have Eq : C.regularBlocks=[D] := by simpa only [TE] using e
      refine ⟨D,by simp only [TE],?_⟩
      simpa only [Eq,countSites,Nat.add_zero] using R1
  exact Or.inr (Or.inr ⟨S4,D,hD,cD,tri⟩)


/-- Height nine either has four singular blocks, or has three and at
least one regular position. The regular count determines the remaining
excess over the antipodal pairs. -/
theorem codim_six_height_nine_residual {m : Nat} {X : Fin m→Fin 6→R} {L}
    {O : OriginData X L} (C : IndexedRank X O) (ho : L.Pairwise orthogBlocks)
    (hp : ∀ D∈L,0<D.count) (ht : countSites L=9)
    (notSpanning : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+6=countSites L ∧ 7≤countSites L)) :
    (C.singularCount=4 ∧
      ((C.regularBlocks=[] ∧ ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2) ∨
       (countSites C.regularBlocks=1 ∧ ∀ B∈C.singularBlocks,B.count=2))) ∨
    (C.singularCount=3 ∧ 1≤countSites C.regularBlocks ∧ countSites C.regularBlocks≤3 ∧
       (countSites C.regularBlocks=3 → ∀ B∈C.singularBlocks,B.count=2) ∧
       (countSites C.regularBlocks=2 → ∃ A∈C.singularBlocks,A.count=3 ∧
         ∀ B∈C.singularBlocks,B≠A→B.count=2) ∧
       (countSites C.regularBlocks=1 → countSites C.singularBlocks=8)) := by
  have low := singular_block_at_least_two C
  have s := C.split_cardinalities.2
  have len := C.anchor_count.2
  have q := count_sites_constant_lower C.singularBlocks low
  obtain ⟨kept,S,vi,part⟩ := C.kept_summary
  have d := pairwise_orthogonal_blocks_dimension C.keptBlocks vi (C.kept_orthogonal ho)
  have p D (h : D∈C.regularBlocks) : 0<D.count :=
    hp D (C.whole_reorder.symm.subset (List.mem_append_left _ h))
  by_cases z : C.singularCount=4
  · refine Or.inl ⟨z,?_⟩
    by_cases r0 : countSites C.regularBlocks=0
    · exact Or.inl ⟨regular_empty_of_zero_sites C.regularBlocks p r0,
        component_one_excess C.singularBlocks low (by omega)⟩
    · exact Or.inr ⟨by omega,count_sites_constant_eq C.singularBlocks low (by omega)⟩
  have S3 : C.singularCount=3 := by omega
  have nz : countSites C.regularBlocks≠0 := by
    intro zero
    exact notSpanning ⟨regular_empty_of_zero_sites C.regularBlocks p zero,by omega,by omega⟩
  refine Or.inr ⟨S3,by omega,by omega,?_,?_,by omega⟩
  · intro h
    exact count_sites_constant_eq C.singularBlocks low (by omega)
  · intro h
    exact component_one_excess C.singularBlocks low (by omega)

end AwgnFieldProjection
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
