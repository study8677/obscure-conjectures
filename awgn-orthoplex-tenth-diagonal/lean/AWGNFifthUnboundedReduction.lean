import AWGNAllSingularBoundedLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

/-- The fifth diagonal reduces to a single singular triple with unbounded
square-root-scaled centroids on every tail. -/
theorem fifth_diagonal_reduce_to_unbounded_triple {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (trip : ∀ (V : Fin ((r+r)+1)→Fin ((r+2)+1)→R)
      (Z : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R ((r+2)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange ((r+r)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) → C.singularCount=r → C.regularBlocks=[] →
      (∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧ ∀ b∈P++Q,b.count=2) →
      (¬∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ D∈centroidBlocks C,∀ j,
        -B≤U t*D.center Z t j ∧ U t*D.center Z t j≤B) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fifth_diagonal_reduce_to_single_triple hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn Hr reg triple
  by_cases bnd : ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ D∈centroidBlocks C,∀ j,
      -B≤U t*D.center Z t j ∧ U t*D.center Z t j≤B
  · obtain ⟨B,B0,N,H⟩ := bnd
    have cnt := hPerm.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
    have Kc := C.kept_summary.1
    have KC : countSites C.keptBlocks=r+1 := by omega
    have KR : C.singularCount=(r-2)+2 := by omega
    let τ := fun t=>t+N
    let Z' := fun t=>Z (τ t)
    let U' := fun t=>U (τ t)
    have hV' i j : RealConverges (fun t=>Z' t i j) (V i j) :=
      convergence_after_common_tail _ _ (hV i j) N
    have cb t D (Dm : D∈centroidBlocks C) j :
        -B≤U' t*D.center Z' t j ∧ U' t*D.center Z' t j≤B :=
      H (τ t) (by dsimp [τ];omega) D Dm j
    have low := all_singular_uniformly_bounded_centroids_lower (by omega : 1≤r-2)
      C hPerm reg ho KC KR Z' hV' U' (divergence_after_common_tail _ hU N)
      (fun t=>hUp (τ t)) K B (fun t=>hZcap (τ t)) B0 cb φ hφ0 hφ1
    intro ε he
    obtain ⟨J,HJ⟩ := low ε he
    refine ⟨J+N,fun t ht=>?_⟩
    have P := HJ (t-N) (by omega)
    change _≤orderedTangentEnergy φ (U (τ (t-N))*U (τ (t-N))) (Z (τ (t-N))) at P
    have E : τ (t-N)=t := by dsimp [τ];omega
    rwa [E] at P
  · exact trip V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn Hr reg triple bnd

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
