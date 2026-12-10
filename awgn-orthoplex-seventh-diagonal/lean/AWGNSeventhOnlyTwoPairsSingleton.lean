import AWGNSixthOnlyTwoPairsSingleton
import AWGNSeventhAfterLargeShapeCensus
import AWGNGeneralSixthSquareLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

set_option maxHeartbeats 3900000 in
theorem seventh_diagonal_reduce_to_two_pairs_singleton {r : Nat} (hr : 5≤r)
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
        C.singularCount=r+1 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock ((((r+r)+1)+1)+1)→R) (ω : CentroidBlock ((((r+r)+1)+1)+1)→R)
        (v : CentroidBlock ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R),
        (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
        (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
        (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Z t j) (v B j)) →
        (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
        (∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>U t*B.center Z t j) (v B j/ω B)) →
        WeightedSixthOnlyTwoPairsSingleton (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply seventh_diagonal_reduce_to_three_large_shapes hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,y,gr,u,up,unit,nonac,L₀,O₀,C₀,hlong,connected,orth,shape⟩ := res
  have close (r0 : C₀.regularBlocks=[]) (rk : C₀.singularBlocks.length+3=H.length) (five : 5≤H.length) :
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (Y t) := by
    have cnt := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
    have Kc := C.kept_summary.1
    have KC : countSites C.keptBlocks=(r+1)+1 := by omega
    have natEq : C₀.singularBlocks.length+F.length=r-2 := by omega
    have lb := weighted_spanning_singular_family_lower C full reg ho KC Y hY T hT ht K hk cu w ω v w0
      hw hv mass finite φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gr nonac C₀ hlong connected orth r0 rk five
    simpa only [natEq] using lb
  rcases shape with ⟨five,s2,two|⟨A,B,rAB,r0,cAB⟩⟩|⟨six,s3,r0,allpairs⟩
  · exact remaining V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg w ω v w0 ω0 hw hv mass finite
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,y,gr,u,up,unit,nonac,L₀,O₀,C₀,hlong,connected,orth,five,s2,two⟩
  · exact close r0 (by have eq:=C₀.anchor_count.2;omega) (by omega)
  · exact close r0 (by have eq:=C₀.anchor_count.2;omega) (by omega)

set_option maxHeartbeats 3600000 in
theorem seventh_diagonal_square_lower {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply seventh_diagonal_reduce_to_two_pairs_singleton hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y U hU Upos _ capU _ _ hY L O C full ho _ cn reg w ω v w0 _ wl vl mass finite res
  have sr : C.singularCount=(r-2)+3 := by omega
  have rr : countSites C.singularTails=(r+1)+1 := by
    have n := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at n
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    have e : countSites C.regularBlocks=0 := by rw [reg];rfl
    omega
  exact weighted_sixth_two_pairs_singleton_lower C full reg ho sr rr Y hY U hU Upos K hk capU
    w ω v w0 wl vl mass finite res φ hφ0 hφ1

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
