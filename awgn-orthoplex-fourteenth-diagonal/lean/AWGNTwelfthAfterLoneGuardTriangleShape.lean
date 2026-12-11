import AWGNTwelfthAfterRankThreeFullProfileShape
import AWGNTwelfthLoneGuardTriangleEnergy
import AWGNTwelfthRankThreeCompleteProfileEnergy
import AWGNTwelfthAfterRankThreeDisjointGuardsShape
import AWGNTwelfthRankThreeDisjointGuardEnergy
import AWGNTwelfthAfterRankThreeRepeatedHeadShape
import AWGNTwelfthRankThreeRepeatedHeadEnergy
import AWGNTwelfthAfterRankThreeOneGuardTripleShape
import AWGNTwelfthRankThreeOneGuardTripleEnergy
import AWGNTwelfthAfterRankThreeTwoGuardOpposedShape
import AWGNTwelfthRankThreeTwoGuardOpposedEnergy
import AWGNTwelfthAfterTwoGuardFullRankSplitShape

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

private theorem seven_count_for_energy (f h r : Nat) (hh : h=7) (key : f+h-6=r-2) : r+4=7+f := by omega

set_option maxHeartbeats 5500000 in
theorem twelfth_after_rank_three_lone_guard_triangle_inner_shape {r : Nat} (K : R) (hk : 0≤K)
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
      ∀ {h f : Nat}, (7≤h) → (h≤9) → (f+h-6=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabelsSixResidual (n:=r+4) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P → TwelfthResidualShape h B.q B.b →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=0)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=1)) →
        (¬(h=6 ∧ B.q=3)) →
        (¬(h=9 ∧ B.q=4 ∧ B.b=1)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=4 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=1)) →
        (¬(h=9 ∧ B.q=3 ∧ B.b=3)) →
        (¬(h=B.q+6 ∧ B.b=2)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.opposed_two_macros P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasOneOriginalGuardTriple P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasRepeatedOriginalGuardOnHead P (fun i j=>v (B.F i) j/ω (B.F i)))) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasDisjointOriginalGuardOppositions P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=1 ∧ B.hasOneOriginalGuardTriple P)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ (V : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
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
      ∀ {h f : Nat}, (7≤h) → (h≤9) → (f+h-6=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabelsSixResidual (n:=r+4) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P → TwelfthResidualShape h B.q B.b →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=0)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=1)) →
        (¬(h=6 ∧ B.q=3)) →
        (¬(h=9 ∧ B.q=4 ∧ B.b=1)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=4 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=1)) →
        (¬(h=9 ∧ B.q=3 ∧ B.b=3)) →
        (¬(h=B.q+6 ∧ B.b=2)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.opposed_two_macros P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasOneOriginalGuardTriple P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasRepeatedOriginalGuardOnHead P (fun i j=>v (B.F i) j/ω (B.F i)))) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasDisjointOriginalGuardOppositions P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
  classical
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs h f hl hi key ω v σ ss B P dep shape
    free op ev guard pure four seven eight guarded h9 fullRank opposed triple repeated disjoint twoGuard yl
  by_cases hit : h=7 ∧ B.q=3 ∧ B.b=1 ∧ B.hasOneOriginalGuardTriple P
  · obtain ⟨hh,hq,hb,tri⟩ := hit
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have cnt : (centroidBlocks C).length=7+f := (centroid_blocks_count C).trans (card.trans (seven_count_for_energy f h r hh key))
    obtain ⟨τ,_ts,E⟩ := B.rank_three_lone_original_guard_triangle_energy C full reg ho (fun t=>Z (σ t))
      (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (fun t=>Up (σ t)) K hk hq hb cnt P tri y yl φ hφ0 hφ1
    have key' : f+1=r-2 := calc
      f+1 = f+7-6 := by rw [Nat.add_sub_assoc (by decide : 6≤7)]
      _ = f+h-6 := (congrArg (fun z : Nat=>f+z-6) hh).symm
      _ = r-2 := key
    exact ⟨τ,by simpa only [key'] using E⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs hl hi key ω v σ ss B P dep shape
      free op ev guard pure four seven eight guarded h9 fullRank opposed triple repeated disjoint twoGuard hit yl

set_option maxHeartbeats 10000000 in
theorem twelfth_diagonal_reduce_after_lone_guard_original_triangle_shape {r : Nat} (hr : 5≤r)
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
      ∀ {h f : Nat}, (7≤h) → (h≤9) → (f+h-6=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabelsSixResidual (n:=r+4) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P → TwelfthResidualShape h B.q B.b →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=0)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=1)) →
        (¬(h=6 ∧ B.q=3)) →
        (¬(h=9 ∧ B.q=4 ∧ B.b=1)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=4 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=1)) →
        (¬(h=9 ∧ B.q=3 ∧ B.b=3)) →
        (¬(h=B.q+6 ∧ B.b=2)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.opposed_two_macros P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasOneOriginalGuardTriple P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasRepeatedOriginalGuardOnHead P (fun i j=>v (B.F i) j/ω (B.F i)))) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2 ∧ B.hasDisjointOriginalGuardOppositions P)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=2)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=1 ∧ B.hasOneOriginalGuardTriple P)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  exact twelfth_diagonal_reduce_after_entire_rank_three_two_guard_profile_shape hr X T K hT ht hk hu cap φ hφ0 hφ1
    (twelfth_after_rank_three_lone_guard_triangle_inner_shape (r:=r) K hk φ hφ0 hφ1 remaining)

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
