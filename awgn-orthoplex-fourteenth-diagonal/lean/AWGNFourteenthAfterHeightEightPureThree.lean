import AWGNFourteenthAfterHeightEightFiveSite
import AWGNFourteenthRankFiveOpposedFirstCompact
import AWGNFourteenthRankFiveTallPairSecondTerminal
import AWGNFourteenthRankFiveRemainingTriangleTerminal
import AWGNFourteenthRankFiveRemainingTetrahedronTerminal
import AWGNFourteenthRankFiveTriplePositiveTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

private theorem height_eight_size_arithmetic {r f : Nat} (hr : 5≤r) (e : f+8-7=r-2) :
    f+1=r-2 ∧ r+5=8+f := by omega

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_height_eight_pure_three {r : Nat} (hr : 5≤r)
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
        ∀ (h f : Nat), 7≤h → h≤10 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ h=8 ∧ B.k j=4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            ¬∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
          ¬(h=B.q+6 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=0) →
          ¬(h=7 ∧ B.q=3 ∧ B.b=1) → ¬(h=7 ∧ B.q=2 ∧ B.b=2) →
          ¬(h=7 ∧ B.q=2 ∧ B.b=3) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=1) →
          ¬(h=8 ∧ B.q=3 ∧ B.b=0) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_height_eight_five_site hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite
  by_cases sh : h=8 ∧ B.q=3 ∧ B.b=0
  · obtain ⟨hh,hq,hb⟩ := sh
    obtain ⟨fa,count0⟩ := height_eight_size_arithmetic (f:=f) hr (by simpa only [hh] using key)
    have cnt : (centroidBlocks C).length=h+f := by rw [centroid_blocks_count,card]; exact count0.trans (congrArg (fun k=>k+f) hh.symm)
    have a5 : B.a=5 := by have eq:=B.height_count;omega
    have count i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : (B.k i+B.k j)+B.k k=5 :=
      (B.three_tail_rank_exact cnt hq i j k ij ik jk).trans a5
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    let ix : Fin B.q := Fin.cast hq.symm (0:Fin 3)
    let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
    have αp j : 0≤α j := by dsimp [α];split <;> grind only
    have αm : AwgnFieldProjection.finSum α=1 := by
      unfold α
      rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    have lift (res : OneMacroTerminalSevenResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+1)) :=
      one_macro_terminal_tangent_energySevenResidual C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
        φ hφ0 hφ1 res
    obtain ⟨z,I,c,sz,Ii,iz,cp,cz⟩ := B.three_pure_macros_active_support_seven hq hb P dep
    rcases sz with rfl|rfl
    · let i := I 0
      let j := I 1
      have ne : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ii e)
      obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ne
      obtain ⟨ρ,rp,rr⟩ := positive_two_support_opposed_ratio (fun u=>(P.cov (I u)).pk.val) c cp cz
      obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ne P (iz 0) (iz 1) ρ rp rr hk sp y yL
      have rank := count i j k ne (Ne.symm ki) (Ne.symm kj)
      rcases H.rank_five_opposed_first_compact ne k ki kj rank sp yL with term|step
      · obtain ⟨term⟩ := term
        obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
          (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
        exact ⟨τ,by simpa only [fa] using e⟩
      · by_cases kp : B.k k=1
        · obtain ⟨τ,_ts,e⟩ := lift (H.rank_five_tall_pair_second_terminal (by omega) k ki kj kp step hk sp yL)
          exact ⟨τ,by simpa only [fa] using e⟩
        · by_cases kt : B.k k=2
          · obtain ⟨τ,_ts,e⟩ := lift (H.rank_five_remaining_triangle_terminal (by omega) k ki kj kt step hk sp yL)
            exact ⟨τ,by simpa only [fa] using e⟩
          · have kk : B.k k=3 := by have m:=B.kpos k;have n:=B.kpos i;have p:=B.kpos j;omega
            obtain ⟨τ,_ts,e⟩ := lift (H.rank_five_remaining_tetrahedron_terminal (by omega) k ki kj kk step hk sp yL)
            exact ⟨τ,by simpa only [fa] using e⟩
    · have rank := count (I 0) (I 1) (I 2) (fun E=>(by decide : (0:Fin 3)≠1) (Ii E))
        (fun E=>(by decide : (0:Fin 3)≠2) (Ii E)) (fun E=>(by decide : (1:Fin 3)≠2) (Ii E))
      obtain ⟨τ,_ts,e⟩ := lift (B.rank_five_triple_positive_terminal P I Ii iz c cp cz rank hk sp y yL)
      exact ⟨τ,by simpa only [fa] using e⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite sh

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
