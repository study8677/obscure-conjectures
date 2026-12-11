import AWGNTenthAfterPureFourPairs
import AWGNTenthWeightedTwoPairsTriangleSingleton
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)

def WeightedTenthAfterMixedHeightEight {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+5 ∧
    4≤H.length ∧ H.length≤8 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ¬(H.length=4 ∧ HeavyConnected v H) ∧
    ¬(H.length=5 ∧ HeavyConnected v H) ∧
    ∃ y : Fin H.length→Fin 5→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 5)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=H.length ∧ 6≤H.length) ∧
      ¬(H.length=8 ∧ C.singularCount=4 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∧
      ¬(H.length=8 ∧ C.singularCount=3 ∧ countSites C.regularBlocks=1 ∧
        ∃ E∈C.singularBlocks,E.count=3 ∧ ∀ B∈C.singularBlocks,B≠E→B.count=2)

set_option maxHeartbeats 8000000 in
theorem tenth_diagonal_reduce_after_mixed_height_eight {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((r+2)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((r+r)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→R) (ω : CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→R)
        (v : CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedTenthAfterMixedHeightEight (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply tenth_diagonal_reduce_after_pure_four_pairs hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,n4⟩ := res
  by_cases h8 : H.length=8 ∧ CC.singularCount=3 ∧ countSites CC.regularBlocks=1 ∧
      ∃ E∈CC.singularBlocks,E.count=3 ∧ ∀ B∈CC.singularBlocks,B≠E→B.count=2
  · obtain ⟨size,ss,rg,E,em,e3,pc⟩ := h8
    have np b (bm : b∈CC.regularBlocks) : 0<b.count :=
      (Cnn _ (CC.whole_reorder.symm.subset (List.mem_append_left _ bm))).nonempty
    have singleton : ∃ D,CC.regularBlocks=[D] ∧ D.count=1 := by
      cases re : CC.regularBlocks with
      | nil => simp [re,countSites] at rg
      | cons D DD =>
        have h := np D (by rw [re]; exact List.mem_cons_self ..)
        have ht : ∀ b∈DD,0<b.count := fun b bm=>np b (by rw [re]; exact List.mem_cons_of_mem _ bm)
        rw [re] at rg
        change D.count+countSites DD=1 at rg
        have es := AwgnFieldProjection.regular_empty_of_zero_sites DD ht (by omega)
        exact ⟨D,by simp [es],by omega⟩
    obtain ⟨D,rD,d1⟩ := singleton
    have keep : countSites C.keptBlocks=r+3 := by
      have M := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at M
      have V := C.kept_summary.1
      omega
    have key : 3+F.length=r-2 := by omega
    have lb := weighted_tenth_two_pairs_triangle_singleton_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr
      D rD d1 size ss E em e3 pc
    simpa only [key] using lb
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,n4,h8⟩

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
