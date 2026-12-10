import AWGNSixthAfterTriangleSingleton
import AWGNSixthFiveSixComponentCensus
import AWGNActualHeavyUnitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

def LargeHeavyNormalShapes {m : Nat} {V : Fin m→Fin 3→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) : Prop :=
    (m=5 ∧ C.singularCount=2 ∧
      ((∃ A B D,C.singularBlocks=[A,B] ∧ A.count=2 ∧ B.count=2 ∧ C.regularBlocks=[D] ∧ D.count=1) ∨
       (∃ A B,C.singularBlocks=[A,B] ∧ C.regularBlocks=[] ∧
         ((A.count=3 ∧ B.count=2) ∨ (A.count=2 ∧ B.count=3))))) ∨
    (m=6 ∧ C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2)

def WeightedSixthLargeShapes {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
      (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+3 ∧
      let A := fun i : Fin H.length=>H.get i
      ∃ y : Fin H.length→Fin 3→R, (∀ i j,dot (v (A i)) (v (A j))=dot (y i) (y j)) ∧
      ∃ u : Fin H.length→R, (∀ i,0<u i) ∧
      (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
      (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
      ∃ (L : List (VectorBlock R 3)) (O : OriginData (fun i j=>y i j/u i) L)
        (C : IndexedRank (fun i j=>y i j/u i) O),
        O.flatten.Perm (List.finRange H.length) ∧
        (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧ LargeHeavyNormalShapes C

set_option maxHeartbeats 2400000 in
theorem sixth_diagonal_reduce_to_three_large_shapes {r : Nat} (hr : 5≤r)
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
        WeightedSixthLargeShapes (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply sixth_diagonal_reduce_to_five_six_heavy hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep⟩ := res
  have cnt := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
  have Kc := C.kept_summary.1
  have KC : countSites C.keptBlocks=r+1 := by omega
  obtain ⟨y,gr,u,up,unit,nonac,L₀,O₀,C₀,hlong,connected,orth⟩ :=
    actual_heavy_unit_geometry C full reg ho KC Y hY T hT ht K cu w ω v w0 hw hv mass H Hn HS hz rfl
  have len : countSites L₀=H.length := by
    have t := hlong.length_eq
    rwa [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at t
  have shape : LargeHeavyNormalShapes C₀ := by
    obtain ⟨s5,s6⟩ := AwgnFieldProjection.sixth_five_six_component_census C₀ orth
      (fun b hb=>(connected b hb).nonempty)
    by_cases five : H.length=5
    · exact Or.inl ⟨five,s5 (len.trans five)⟩
    · have six : H.length=6 := by omega
      exact Or.inr ⟨six,s6 (len.trans six)⟩
  exact remaining V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite
    ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,y,gr,u,up,unit,nonac,L₀,O₀,C₀,hlong,connected,orth,shape⟩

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
