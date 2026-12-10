import AWGNPackingPairLimits

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- Orthoplex bound, including the component structure at equality. -/
theorem nonacute_direction_packing {m d : Nat} (V : Fin m→Fin d→R)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0) :
    m≤2*d ∧ (m=2*d→
      ∃ L : List (VectorBlock R d), ∃ O : OriginData V L,
        O.flatten.Perm (List.finRange m) ∧ L.length=d ∧ L.Pairwise orthogBlocks ∧
        ∀ B∈L, ∃ e : B.count=2,
          ∀ j,B.vector (Fin.cast e.symm 0) j= -B.vector (Fin.cast e.symm 1) j) := by
  obtain ⟨L,O,hPerm,hConn,ho⟩ := unrestricted_components V hu hz
  obtain ⟨C⟩ := rank_origins_exists O hConn
  have hCount := hPerm.length_eq
  rw [origin_flatten_length,List.length_finRange] at hCount
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  refine ⟨by omega,fun eq=>?_⟩
  have sing : C.singularCount=d := by omega
  have sat : countSites L=2*C.singularCount := by omega
  have ⟨noReg,_⟩ := saturated_rank_has_only_pairs C sat (fun B hb=>(hConn B hb).nonempty)
  have Q := C.whole_reorder.length_eq
  rw [noReg,List.nil_append,C.anchor_count.2,sing] at Q
  exact ⟨L,O,hPerm,Q,ho,saturated_rank_antipodes C sat (fun B hb=>(hConn B hb).nonempty)⟩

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
