import AWGNFourteenthAfterHeightElevenFivePairs
import AWGNFourteenthWeightedLowDependentWithCounts

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_to_dependent_low_frame {r : Nat} (hr : 5≤r)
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
        ∀ (h f : Nat), 2≤h → h≤11 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_height_eleven_five_pairs hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,multi,prior,shape⟩ := res
  have len := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
  have Ckeep := C.kept_summary.1
  have keep : countSites C.keptBlocks=r+5 := by omega
  have key : F.length+H.length-7=r-2 := by omega
  have H11 (h : H.length=11) : CC.singularCount=4 := by
    have hs := fo.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at hs
    have hp (B : VectorBlock R 7) (hb : B∈LL) : 0<B.count := (Cnn B hb).nonempty
    rcases AwgnFieldProjection.rank_seven_height_eleven_nonspanning_inventory CC hs h hp OOr nsp with ⟨five,_⟩|⟨four,_⟩
    · exact False.elim (shape ⟨h,five⟩)
    · exact four
  have low := weighted_fourteenth_low_multisimplex_reduce_to_dependent_with_countsSevenResidual C full reg ho keep
    Z hZ U hU Up K hk Ucap w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp
    rfl rfl y u up gram nonac CC fo Cnn OOr multi (by
      intro σ ss B P bq bc pa de
      have yL i j := limit_along_strict_steps _ _ (fin _ (B.fm i) (B.fp i) j) σ ss
      have penultimate (h : H.length=11) : B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3 := by
        have q := bq.trans (H11 h)
        have size := B.size
        have height := B.height_count
        have count := B.min_count
        have regpos : 0<countSites CC.regularBlocks := by
          apply Nat.pos_of_ne_zero
          intro z
          have hp (b : VectorBlock R 7) (bm : b∈CC.regularBlocks) : 0<b.count :=
            (Cnn b (CC.whole_reorder.symm.subset (List.mem_append_left _ bm))).nonempty
          exact prior ⟨h,AwgnFieldProjection.regular_empty_of_zero_sites _ hp z⟩
        exact ⟨q,by omega,by omega,by omega⟩
      simpa only [key] using remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs
        w ω v w0 wl vl mass fin H.length F.length hl hi key σ ss B P de pa penultimate yL)
  simpa only [key] using low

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
