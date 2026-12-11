import AWGNSixthAfterDependentPair
import AWGNSixthConnectedTriangleDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)

def WeightedSixthAfterConnectedTriangleResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
      (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+3 ∧
      3≤H.length ∧ H.length≤6 ∧ (¬AwgnFieldProjection.CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
      ¬(H.length=4 ∧ HeavyConnected v H) ∧ ¬(H.length=3 ∧ HeavyConnected v H)

theorem sixth_diagonal_reduce_past_connected_triangle {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R)
      (Z : Nat→Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((r+2)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((r+r)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
        C.singularCount=r+1 → C.regularBlocks=[] →
      (∀ b∈C.singularBlocks,b.count=2) →
      ∀ (w : Nat→CentroidBlock (((r+r)+1)+1)→R) (ω : CentroidBlock (((r+r)+1)+1)→R)
        (v : CentroidBlock (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R),
        (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
        (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
        (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Z t j) (v B j)) →
        (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
        (∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>U t*B.center Z t j) (v B j/ω B)) →
        WeightedSixthAfterConnectedTriangleResidual (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply sixth_diagonal_reduce_past_dependent_pair hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y S hS hSp uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,hc⟩ := res
  by_cases h3 : H.length=3 ∧ HeavyConnected v H
  · have cnt := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
    have Kc := C.kept_summary.1
    have KC : countSites C.keptBlocks=r+1 := by omega
    have KR : C.singularCount=(r-2)+3 := by omega
    exact weighted_sixth_connected_triangle_dispatch C full reg ho KC KR Y hY S hS hSp K hk cu
      w ω v w0 hw hv mass finite φ hφ0 hφ1 H F Hn Fn HS FS hz fp lens h3.1 h3.2 dep
  · exact remaining V Y S hS hSp uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,hc,h3⟩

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
