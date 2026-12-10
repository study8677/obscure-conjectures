import AWGNSeventhRegularPairClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank ConnectedUnitBlock VectorBlock orthogBlocks)

theorem seventh_diagonal_reduce_to_two_residual_classes {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R)
      (Z : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R ((((r+2)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange ((((r+r)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      ((C.singularCount=r ∧ ∃ B,C.regularBlocks=[B] ∧ B.count=3 ∧
          ∀ D∈C.singularBlocks,D.count=2) ∨
       (C.singularCount=r+1 ∧ C.regularBlocks=[] ∧
          ∃ B∈C.singularBlocks,B.count=3 ∧ ∀ D∈C.singularBlocks,D≠B→D.count=2)) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply seventh_diagonal_reduce_to_three_residual_classes hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up zu cz vu vo hZ L O C full ho conn h
  rcases h with ⟨_,B,br,b2,_⟩|rem
  · obtain ⟨i,j,ne,neg,pos,small⟩ := AwgnFieldProjection.sole_regular_pair_original C full ho conn B br b2
    have a := limit_dot _ _ _ _ (hZ j) (hZ i)
    have others t ti tj := small t ti tj
    refine seventh_diagonal_remove_regular_pair hr Z U K hU Up hk zu cz i j ne _ neg pos a ?_ φ hφ0 hφ1
    intro t ti tj
    obtain ⟨h1,h2⟩ := others t ti tj
    exact ⟨by simpa only [h1] using limit_dot _ _ _ _ (hZ t) (hZ i),
      by simpa only [h2] using limit_dot _ _ _ _ (hZ t) (hZ j)⟩
  · exact remaining V Z U hU Up zu cz vu vo hZ L O C full ho conn rem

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
