import AWGNSeventhAllPairsResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)

def AllSingularCodimThreeInput {m a k : Nat} (X : Nat→Fin m→Fin (a+3)→R) : Prop :=
  ∃ (V : Fin m→Fin (a+3)→R) (L : List (VectorBlock R (a+3))) (O : OriginData V L) (C : IndexedRank V O),
    (∀ i j,RealConverges (fun t=>X t i j) (V i j)) ∧ (∀ i,dot (V i) (V i)=1) ∧
    (∀ i j,i≠j→dot (V i) (V j)≤0) ∧ O.flatten.Perm (List.finRange m) ∧
    L.Pairwise orthogBlocks ∧ (∀ B∈L,ConnectedUnitBlock B) ∧ C.singularCount=k+3 ∧ C.regularBlocks=[]

set_option maxHeartbeats 3900000 in
theorem all_singular_codim_three_reduce_to_all_singular {m a k : Nat} (_hk3 : 3≤k) (_sites : m=a+k+3)
    (X : Nat→Fin m→Fin (a+3)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (_hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (_hφ0 : ∀ a,0≤φ a) (_hφ1 : ∀ a,1+a≤φ a)
    (input : AllSingularCodimThreeInput (k:=k) X)
    (remaining : ∀ (V : Fin m→Fin (a+3)→R)
      (Z : Nat→Fin m→Fin (a+3)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (a+3))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange m) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
        C.singularCount=k+3 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  obtain ⟨V,L,O,C,hV,vu,vo,full,ho,conn,rk,reg⟩ := input
  exact remaining V X T hT ht hu cap vu vo hV L O C full ho conn rk reg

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
