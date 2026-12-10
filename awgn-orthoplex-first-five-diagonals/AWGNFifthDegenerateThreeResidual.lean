import AWGNWeightedFourResidualDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

/-- For the fifth diagonal only the degenerate heavy triple remains. -/
theorem fifth_diagonal_reduce_to_degenerate_three {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin ((r+r)+1)→Fin ((r+2)+1)→R)
      (L : List (VectorBlock R ((r+2)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange ((r+r)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) → C.singularCount=r → C.regularBlocks=[] →
      (∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧ ∀ b∈P++Q,b.count=2) →
      (∀ i,dot (V i) (V i)=1) → (∀ i j,i≠j→dot (V i) (V j)≤0) →
      ∀ (Y : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (U : Nat→R),
      (∀ i j,RealConverges (fun t=>Y t i j) (V i j)) →
      DivergesPositively U → (∀ t,0<U t) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      ∀ (w : Nat→CentroidBlock ((r+r)+1)→R) (ω : CentroidBlock ((r+r)+1)→R)
        (v : CentroidBlock ((r+r)+1)→Fin ((r+2)+1)→R),
      (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
      (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
      (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Y t j) (v B j)) →
      (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
      (∀ B∈centroidBlocks C,0<ω B→∀ j, RealConverges (fun t=>U t*B.center Y t j) (v B j/ω B)) →
      WeightedDegenerateThreeResidual (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Y t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fifth_diagonal_reduce_to_single_triple hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn Hr reg triple
  have cnt := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
  have Kc := C.kept_summary.1
  have KC : countSites C.keptBlocks=r+1 := by omega
  have KR : C.singularCount=(r-2)+2 := by omega
  exact all_singular_weighted_residual_reduction (by omega : 1≤r-2)
    C hPerm reg ho KC KR Z hV U hU hUp K hZcap φ hφ0 hφ1
    (by
      intro Y U hY hU hUp cu hu w ω v w0 ω0 hw hv mass finite res
      rcases weighted_opposite_or_three_four_dispatch (by omega : 1≤r-2) C hPerm reg ho KC KR
        Y hY U hU hUp K hk cu w ω v w0 hw hv mass finite φ hφ0 hφ1 res with low|rem
      · exact low
      · rcases weighted_spanning_three_or_degenerate_four_dispatch (by omega : 1≤r-2) C hPerm reg ho KC KR
          Y hY U hU hUp K hk cu w ω v w0 hw hv mass finite φ hφ0 hφ1 rem with low|hard
        · exact low
        · rcases weighted_four_or_degenerate_three_dispatch C hPerm reg ho KC KR
            Y hY U hU hUp K hk cu w ω v w0 hw hv mass finite φ hφ0 hφ1 hard with low|last
          · exact low
          · exact remaining V L O C hPerm ho hConn Hr reg triple vunit voff
              Y U hY hU hUp cu hu w ω v w0 ω0 hw hv mass finite last) hZu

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
