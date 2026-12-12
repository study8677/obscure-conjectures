import AWGNPackingPairLimits
import AWGNBoundedPhysicalFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot countSites OriginData IndexedRank ConnectedUnitBlock orthogBlocks)

/-- Fourth-diagonal analytic lower bound reduced to the all-antipodal branch.
The third-branch proof is an explicit input and is not discharged here. -/
theorem fourth_diagonal_reduce_to_paired_limit {m d k : Nat} (hm : m=d+k)
    (hk : 1<k) (hd : d≤k+4) (V : Fin m→Fin d→R)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax)
    (hinf : DivergesPositively s)
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u)
    (hPaired : ∀ (L : List (AwgnFieldProjection.VectorBlock R d))
      (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) →
      (∀ b∈L,ConnectedUnitBlock b) → L.Pairwise orthogBlocks →
      C.singularCount=k+2 → (∀ b∈L,b.count=2) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (s t) (X t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (s t) (X t) := by
  obtain ⟨L,O,hPerm,hConn,ho⟩ := AwgnFieldProjection.unrestricted_components V hu hz
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O hConn
  have hNodup := hPerm.symm.nodup (List.nodup_finRange m)
  have hCount := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange,hm] at hCount
  rcases AwgnFieldProjection.rank_branches_fourth_diagonal C hCount hd ho with first|second|third
  · exact physical_rank_k_ordered_energy C hCount first hk ho hu hConn hNodup hz X hX s Cmax hC hs hOff φ hφ0 hφ1
  · exact physical_rank_one_ordered_energy C hCount second hk ho hu hNodup hConn hz X hX s Cmax hC hs hOff hinf φ hφ0 hφ1
  · have H := AwgnFieldProjection.fourth_diagonal_third_branch_only_pairs C hCount hd third hConn
    exact hPaired L O C hPerm hConn ho third H.2.2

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
