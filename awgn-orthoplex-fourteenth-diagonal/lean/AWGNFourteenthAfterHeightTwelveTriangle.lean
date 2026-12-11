import AWGNFourteenthBelowThirteenAfterOneSingular
import AWGNFourteenthHeightTwelve
import AWGNFourteenthWeightedFourPairsTriangleSingletonSevenResidual

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem twelve_nonspanning_heavy_inventory_general {m : Nat} {V : Fin m→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (sites : countSites L=m) (hm : m=12) (hp : ∀ B∈L,0<B.count) (ho : L.Pairwise orthogBlocks)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=m ∧ 8≤m)) :
    (C.singularCount=6 ∧ C.regularBlocks=[] ∧ (∀ B∈C.singularBlocks,B.count=2)) ∨
    (C.singularCount=5 ∧ (
      (countSites C.regularBlocks=1 ∧ ∃ D∈C.singularBlocks,D.count=3 ∧
        ∀ B∈C.singularBlocks,B≠D→B.count=2) ∨
      (countSites C.regularBlocks=2 ∧ ∀ B∈C.singularBlocks,B.count=2))) := by
  obtain ⟨rr,minSites,hi,_⟩ := C.kept_summary
  have kept := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  have rankCases : C.singularCount=6 ∨ C.singularCount=5 := by omega
  rcases rankCases with six|five
  · obtain ⟨reg,pairs⟩ := sixth_rank_maximal_pair_split C (by omega) hp
    exact Or.inl ⟨six,reg,pairs⟩
  · have len := C.anchor_count.2
    have split := C.split_cardinalities.2
    have lo := singular_block_at_least_two C
    have n := count_sites_constant_lower C.singularBlocks lo
    have rb (b : VectorBlock R 7) (hb : b∈C.regularBlocks) : 0<b.count :=
      hp b (C.whole_reorder.symm.subset (List.mem_append_left _ hb))
    have nz : countSites C.regularBlocks≠0 := by
      intro z
      have reg := regular_empty_of_zero_sites C.regularBlocks rb z
      exact nsp ⟨reg,by omega,by omega⟩
    refine Or.inr ⟨five,?_⟩
    rcases (show countSites C.regularBlocks=1 ∨ countSites C.regularBlocks=2 by omega) with H|H
    · exact Or.inl ⟨H,component_one_excess C.singularBlocks lo (by omega)⟩
    · exact Or.inr ⟨H,count_sites_constant_eq C.singularBlocks lo (by omega)⟩

theorem regular_sites_one_singleton_seven {m : Nat} {V : Fin m→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hp : ∀ b∈L,0<b.count) (rsite : countSites C.regularBlocks=1) :
    ∃ D,C.regularBlocks=[D] ∧ D.count=1 := by
  have rb (b : VectorBlock R 7) (hb : b∈C.regularBlocks) : 1≤b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append_left _ hb))
  cases e : C.regularBlocks with
  | nil => simp [e,countSites] at rsite
  | cons D L' =>
    have d : 1≤D.count := rb D (by simp [e])
    have tail : ∀ b∈L',1≤b.count := fun b bm=>rb b (by simp [e,bm])
    have low := count_sites_constant_lower L' tail
    rw [e] at rsite
    simp only [countSites] at rsite
    have nil : L'=[] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨D,by rw [nil],?_⟩
    simpa [nil,countSites] using rsite

end AwgnFieldProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

def WeightedFourteenthAfterHeightTwelveTriangle {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+7 ∧
    2≤H.length ∧ H.length≤12 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ∃ y : Fin H.length→Fin 7→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 7)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=H.length ∧ 8≤H.length) ∧
      ¬(H.length=12 ∧ C.singularCount=6) ∧ 2≤C.singularCount ∧ ¬(H.length=12 ∧ countSites C.regularBlocks=1)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_height_twelve_triangle {r : Nat} (hr : 5≤r)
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
        WeightedFourteenthAfterHeightTwelveTriangle (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_below_thirteen_after_one_singular hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,pure,multi⟩ := res
  by_cases shape : H.length=12 ∧ countSites CC.regularBlocks=1
  · have hs := fo.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at hs
    have hp (B : VectorBlock R 7) (hb : B∈LL) : 0<B.count := (Cnn B hb).nonempty
    have inv := AwgnFieldProjection.twelve_nonspanning_heavy_inventory_general CC hs shape.1 hp OOr nsp
    rcases inv with ⟨six,_,_⟩ | ⟨five,⟨_,E,eS,e3,pairs⟩ | ⟨two,_⟩⟩
    · exact False.elim (pure ⟨shape.1,six⟩)
    · obtain ⟨D,reg',d1⟩ := AwgnFieldProjection.regular_sites_one_singleton_seven CC hp shape.2
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have Ckeep := C.kept_summary.1
      have keep : countSites C.keptBlocks=r+5 := by omega
      have key : 5+F.length=r-2 := by omega
      have low := weighted_fourteenth_four_pairs_triangle_singleton_lowerSevenResidual C full reg ho keep
        Z hZ U hU Up K hk Ucap w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp
        rfl rfl y u up gram nonac CC fo Cnn OOr D reg' d1 shape.1 five E eS e3 pairs
      simpa only [key] using low
    · exact False.elim (by omega)
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,pure,multi,shape⟩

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
