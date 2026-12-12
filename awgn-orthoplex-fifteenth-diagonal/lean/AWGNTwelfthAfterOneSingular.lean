import AWGNTwelfthAfterRankFiveTallSimplexes
import AWGNTenthWeightedLowHeightSingleSimplexSixResidual
import AWGNTenthLowHeightInventory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)

def WeightedTwelfthAfterOneSingular {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+6 ∧
    2≤H.length ∧ H.length≤9 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ∃ y : Fin H.length→Fin 6→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 6)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+6=H.length ∧ 7≤H.length) ∧
      ¬(H.length=9 ∧ C.regularBlocks=[]) ∧ 2≤C.singularCount

set_option maxHeartbeats 8000000 in
theorem twelfth_diagonal_reduce_after_one_singular {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+4 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→R) (ω : CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→R)
        (v : CentroidBlock (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedTwelfthAfterOneSingular (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twelfth_diagonal_reduce_after_rank_five_tall_simplexes hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,h9⟩ := res
  have scaled i j : dot (v (H.get i)) (v (H.get j))=
      (u i*u j)*dot (fun l=>y i l/u i) (fun l=>y j l/u j) := by
    have eq i : (fun l=>u i*(y i l/u i))=y i := by
      funext l
      have E := AwgnFieldToolkit.div_mul_cancel (a:=y i l) (show u i≠0 by have P:=up i;grind only)
      grind only
    rw [gram,←eq i,←eq j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have posCount := dependent_gram_transfer_forces_singular_component CC fo OOr (fun i=>v (H.get i)) u up scaled dep
  by_cases one : CC.singularCount=1
  · have LH := fo.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at LH
    have kept := CC.kept_summary.1
    have vI := CC.kept_summary.2.2.1
    have rank6 := AwgnFieldProjection.pairwise_orthogonal_blocks_dimension CC.keptBlocks vI (CC.kept_orthogonal OOr)
    have small : H.length≤7 := by omega
    have length1 : CC.singularBlocks.length=1 := CC.anchor_count.2.trans one
    obtain ⟨B,Bsing⟩ : ∃ B,CC.singularBlocks=[B] := by
      cases e : CC.singularBlocks with
      | nil => simp [e] at length1
      | cons B tail =>
        have E : tail=[] := List.length_eq_zero_iff.mp (by simp only [e,List.length_cons] at length1; omega)
        exact ⟨B,by simp only [E]⟩
    have Bpos := AwgnFieldProjection.singular_block_at_least_two CC B (by simp [Bsing])
    have count := CC.split_cardinalities.2
    rw [Bsing] at count
    simp only [countSites,Nat.add_zero] at count
    have baseLen := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at baseLen
    have base := C.kept_summary.1
    have keep : countSites C.keptBlocks=r+4 := by omega
    have key : F.length+H.length-6=r-2 := by omega
    have low := weighted_tenth_low_height_single_simplex_lowerSixResidual C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr
      B Bsing Bpos (by omega) small
    simpa only [key] using low
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,h9,by omega⟩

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
