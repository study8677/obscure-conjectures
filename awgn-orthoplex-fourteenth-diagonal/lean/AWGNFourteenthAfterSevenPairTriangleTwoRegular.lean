import AWGNTenthAfterSevenPairTriangleTwoRegular
import AWGNFourteenthAfterSevenTwoPairsThreeRegular

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)



set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_seven_pair_triangle_two_regular {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining7 : FourteenthRemainingSeven r K φ)
    (remaining6 : FourteenthRemainingSix r K φ)
    (remaining : ∀ (V : Fin (r+r+10)→Fin (r+12)→R)
      (Z : Nat→Fin (r+r+10)→Fin (r+12)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+12))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+10)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedTenthAfterSevenPairTriangleTwoRegular (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_seven_two_pairs_three_regular hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining7:=remaining7) (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,old,old2,old3⟩ := res
  by_cases hit : H.length=7 ∧ countSites CC.regularBlocks=2 ∧
      ∃ idx : Fin 2→Fin CC.singularBlocks.length,Function.Injective idx ∧
        ∀ i,(CC.singularBlocks.get (idx i)).count=pairTriangleArity i
  · obtain ⟨height,reg0,idx,ii,sizes⟩ := hit
    have keep : countSites C.keptBlocks=r+7 := by
      have M := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at M
      have V := C.kept_summary.1
      omega
    have key : 2+F.length=r-2 := by omega
    have lb := weighted_tenth_pair_triangle_two_regular_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr reg0 idx ii sizes
    simpa only [key] using lb
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,old,old2,old3,hit⟩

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
