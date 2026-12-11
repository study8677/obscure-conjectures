import AWGNSixthAfterFourRegularTwo
import AWGNWeightedTwoOppositePairsAllReceiver
import AWGNActualFourHeavyTwoPairLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)

/-- Four-heavy cases still requiring an energy argument after the
regular-two branch. The unit model and its actual Gram are retained. -/
def FourHeavyAfterAllTwoPairReceiver {m d : Nat} (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (four : HH.length=4) : Prop :=
  let I : Fin 4→CentroidBlock m := fun i=>HH.get (Fin.cast four.symm i)
  ∃ y : Fin 4→Fin 3→R, (∀ i j,dot (v (I i)) (v (I j))=dot (y i) (y j)) ∧
  ∃ u : Fin 4→R, (∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
  ∃ (L : List (VectorBlock R 3)) (O : OriginData (fun i j=>y i j/u i) L)
    (C : IndexedRank (fun i j=>y i j/u i) O),
    O.flatten.Perm (List.finRange 4) ∧ (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      (C.singularCount=1 ∧ ∃ A,C.singularBlocks=[A] ∧ A.count=3 ∧
         ∃ B,C.regularBlocks=[B] ∧ B.count=1)

def WeightedSixthAfterAllTwoPairReceiverResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
      (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+3 ∧
      4≤H.length ∧ H.length≤6 ∧ (¬AwgnFieldProjection.CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
      (5≤H.length ∨ ∃ four:H.length=4, FourHeavyAfterAllTwoPairReceiver v H four)

private theorem two_pair_nonzero_finite_count {r f : Nat} (hr : 5≤r) (h : 4+f=(r-2)+3) : f=(r-2)-1 := by omega

theorem sixth_diagonal_reduce_past_all_two_pair_receiver_with_engine {r : Nat} (hr : 5≤r)
    (ReceiverEngine : PhysicalDualReceiverEngine)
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
        WeightedSixthAfterAllTwoPairReceiverResidual (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply sixth_diagonal_reduce_past_four_regular_two hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,co⟩ := res
  have forward (co : 5≤H.length ∨ ∃ four:H.length=4,FourHeavyAfterAllTwoPairReceiver v H four) :=
    remaining V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,co⟩
  rcases co with Hbig|⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,cases4⟩
  · exact forward (Or.inl Hbig)
  · rcases cases4 with ⟨sn,sr,sz⟩|triangle
    · obtain ⟨A,B,am,bm,az,bz,ai,AB,oppA,oppB,cA,cB,ca,cb,relA,relB⟩ :=
        actual_four_heavy_two_pair_labels (centroidBlocks C) ω v H Hn HS hz four y u up g unit nonac
          C0 OC OO sn sr sz
      have cnt := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
      have Kc := C.kept_summary.1
      have KC : countSites C.keptBlocks=r+1 := by omega
      have len4 : 4+F.length=(r-2)+3 := by simpa only [four] using lens
      have lens' : F.length=(r-2)-1 := two_pair_nonzero_finite_count hr len4
      have natEq : ((r-2)-1)+1=r-2 := by omega
      have lc : (centroidBlocks C).length=4+((r-2)-1) := by
        rw [centroid_blocks_count,rank]
        omega
      have HH := weighted_labelled_two_opposite_pairs_all_receiver_lower ReceiverEngine C full reg ho KC Y hY T hT ht K hk cu w ω v w0
        hw hv mass finite φ hφ0 hφ1 A B F Fn am bm FS az bz fp lens' ai cA cB ca cb relA relB AB oppA oppB lc
      simpa only [natEq] using HH
    · exact forward (Or.inr ⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,triangle⟩)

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
