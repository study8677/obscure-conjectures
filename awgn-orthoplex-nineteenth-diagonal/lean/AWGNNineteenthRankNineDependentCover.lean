import AWGNNineteenthRemainingNine
import AWGNArbitraryDimensionCompactRemainder
import AWGNWeightedLowHeightSingleSimplexAnyResidual
import AWGNWeightedLowDependentWithCountsAnyResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem nineteenth_rank_nine_reduce_to_dependent_cover {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+15)→Fin (r+17)→R)
      (Z : Nat→Fin (r+r+15)→Fin (r+17)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+17))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+15)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+7 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock (r+r+15)→R) (ω : CentroidBlock (r+r+15)→R)
        (v : CentroidBlock (r+r+15)→Fin (r+17)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 2≤h → h≤17 → f+h-9=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : LowFamilyLabelsAnyResidual (n:=r+8) (f:=f) (zdim:=9) (centroidBlocks C) ω v h)
          (P : VariableSimplexFrameAnyResidual (n:=r+8) (zdim:=9) (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) →
          (h=2*B.q+B.b+1→∃ i,B.k i=2 ∧ ∀ j,j≠i→B.k j=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    NineteenthRemainingNine r K φ := by
  intro V X T hT Tp Tu Tcap vu vo hX L O C full ho conn card reg
  have len := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
  have kept := C.kept_summary.1
  have keep : countSites C.keptBlocks=r+8 := by omega
  have rank : C.singularCount=(r-2)+(8+1) := by omega
  apply all_singular_reduce_to_arbitrary_dependent_nonspanning (d:=8)
    (by omega : 1≤r-2) (by omega) C full reg ho keep rank X hX T hT Tp K hk Tcap φ hφ0 hφ1 ?_ Tu
  intro Z U hZ hU Up Ucap Uu w ω v w0 _ω0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp⟩ := res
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
    have rank8 := AwgnFieldProjection.pairwise_orthogonal_blocks_dimension CC.keptBlocks vI (CC.kept_orthogonal OOr)
    have small : H.length≤10 := by omega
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
    have keep : countSites C.keptBlocks=r+8 := by omega
    have key : F.length+H.length-9=r-2 := by omega
    have low := weighted_low_height_single_simplex_lowerAnyResidual (n:=r+8) (zdim:=9) C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr
      B Bsing Bpos (by omega) small
    simpa only [key] using low
  · have multi : 2≤CC.singularCount := by omega
    have len := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
    have Ckeep := C.kept_summary.1
    have keep : countSites C.keptBlocks=r+8 := by omega
    have key : F.length+H.length-9=r-2 := by omega
    have low := weighted_low_multisimplex_reduce_to_dependent_with_countsAnyResidual (n:=r+8) (zdim:=9) C full reg ho keep
      Z hZ U hU Up K hk Ucap w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp
      rfl rfl y u up gram nonac CC fo Cnn OOr multi (by
        intro σ ss B P bq bc pa tri de
        have yL i j := limit_along_strict_steps _ _ (fin _ (B.fm i) (B.fp i) j) σ ss
        simpa only [key] using remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin H.length F.length hl (by omega) key σ ss B P de pa tri yL)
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
