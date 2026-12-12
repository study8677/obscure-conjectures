import AWGNFourteenthBelowHeightTwelve
import AWGNFourteenthHeightElevenCensus
import AWGNFourteenthWeightedFourPairsTriangleSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

def WeightedFourteenthAfterHeightElevenPureTriangle {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+7 ∧
    2≤H.length ∧ H.length≤11 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ∃ y : Fin H.length→Fin 7→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 7)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=H.length ∧ 8≤H.length) ∧ 2≤C.singularCount ∧
      ¬(H.length=11 ∧ C.regularBlocks=[])

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_height_eleven_pure_triangle {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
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
      C.singularCount=r+5 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedFourteenthAfterHeightElevenPureTriangle (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_below_height_twelve hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,multi⟩ := res
  by_cases shape : H.length=11 ∧ CC.regularBlocks=[]
  · have hs := fo.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at hs
    have hp (B : VectorBlock R 7) (hb : B∈LL) : 0<B.count := (Cnn B hb).nonempty
    rcases AwgnFieldProjection.rank_seven_height_eleven_nonspanning_inventory CC hs shape.1 hp OOr nsp with
      ⟨five,⟨one,_⟩ | ⟨_,P,E,Q,es,e3,other⟩⟩ | ⟨four,_⟩
    · simp [shape.2,countSites] at one
    · have mE : E∈CC.singularBlocks := by simp [es]
      have pairs B (mem : B∈CC.singularBlocks) (ne : B≠E) : B.count=2 := by
        rw [es] at mem
        rcases List.mem_append.mp mem with hp|hq
        · exact other B (List.mem_append_left _ hp)
        · rcases List.mem_cons.mp hq with eq|hq
          · exact False.elim (ne eq)
          · exact other B (List.mem_append_right _ hq)
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have Ckeep := C.kept_summary.1
      have keep : countSites C.keptBlocks=r+5 := by omega
      have key : 4+F.length=r-2 := by omega
      have low := weighted_fourteenth_four_pairs_triangle_lowerSevenResidual C full reg ho keep
        Z hZ U hU Up K hk Ucap w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp
        rfl rfl y u up gram nonac CC fo Cnn OOr shape.2 shape.1 five E mE e3 pairs
      simpa only [key] using low
    · have sl := CC.anchor_count.2
      exact False.elim (nsp ⟨shape.2,by omega,by omega⟩)
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,multi,shape⟩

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
