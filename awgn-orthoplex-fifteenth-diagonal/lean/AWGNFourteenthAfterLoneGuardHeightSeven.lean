import AWGNFourteenthAfterLoneGuardMixedPair
import AWGNFourteenthRankThreeOpposedActualEntry
import AWGNFourteenthOpposedLoneGuardCanonical
import AWGNFourteenthOpposedLoneGuardTriangleTerminal
import AWGNFourteenthOpposedHeadWithLoneGuardCloses
import AWGNFourteenthOpposedHeadAndRetainedCloses
import AWGNFourteenthOpposedRetainedWithLoneGuardCloses
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_lone_guard_height_seven {r : Nat} (hr : 5≤r)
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
          ¬(h=7 ∧ B.q=3 ∧ B.b=1) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_lone_guard_mixed_pair hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure pair
  by_cases sh : h=7 ∧ B.q=3 ∧ B.b=1
  · obtain ⟨hh,hq,hb⟩ := sh
    obtain ⟨i,j,c0,ij,iz,jz,rp,opp⟩ := pair hh hq hb
    have anti : (P.cov i).pk.val=(fun a=> -(c0*(P.cov j).pk.val a)) := funext (fun a=>by have e:=opp a;grind only)
    obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ij
    have cnt : (centroidBlocks C).length=h+f := by rw [centroid_blocks_count,card];omega
    have upper := B.three_tail_rank_upper cnt i j k ij (Ne.symm ki) (Ne.symm kj)
    have rank : (B.k i+B.k j)+B.k k=3 := by
      have a:=B.kpos i;have b:=B.kpos j;have c:=B.kpos k
      omega
    let d : Fin B.b := ⟨0,by omega⟩
    have fa : f=r-2 := by omega
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    obtain ⟨H,oldG,qd,⟨packet⟩⟩ := B.rank_three_opposed_pair_prepared_entry P i j k ij ki kj iz jz c0 rp anti hk sp y yL
    have closed : Nonempty (TwoMacroSubtargetWitness (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F f) ∨
        OneMacroTerminalSevenResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F f ∨
        Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈centroidBlocks C)
          (fun t=>centroidCodeScaled Z U (σ t)) B.F f) := by
      rcases packet.opposed_lone_guard_canonical ki kj rank d qd sp yL with sized|pairs|⟨hz,kz,y0,tri,bi⟩
      · exact Or.inr (Or.inr sized)
      · let p := (P.cov k).pk
        obtain ⟨b,e,ne,pairs⟩ := pairs
        rcases plane_pair_support_explicit _ _ _ b e ne pairs with ⟨hz,kz,e,other,yorth⟩|⟨hz,_dz,e,other,yorth⟩|⟨kz,_dz,e,other,yorth⟩
        · have pr : PositivePairCancellation packet.x p.val := e
          obtain ⟨c,cp,ce⟩ := positive_pair_ratio pr
          have gd : dot p.val (v (B.D d))=0 := (other 2 (by decide) (by decide)).2
          have qy u : dot p.val (y u)=0 := (yorth u).2
          exact Or.inr (Or.inl (packet.opposed_head_and_retained_close ki kj rank d (qd d) gd qy hz kz c cp ce hk sp yL))
        · have pr : PositivePairCancellation packet.x (v (B.D d)) := e
          have dk : dot (v (B.D d)) p.val=0 := (other 1 (by decide) (by decide)).2
          have dy u : dot (v (B.D d)) (y u)=0 := (yorth u).2
          rcases packet.opposed_head_absorbs_lone_guard_closes oldG ki kj rank d (qd d) hz pr dk dy hk sp yL with w|w
          · exact Or.inl w
          · exact Or.inr (Or.inl w)
        · have pr : PositivePairCancellation p.val (v (B.D d)) := e
          have dx : dot (v (B.D d)) packet.x=0 := (other 0 (by decide) (by decide)).2
          have dy u : dot (v (B.D d)) (y u)=0 := (yorth u).2
          rcases packet.opposed_retained_absorbs_lone_guard_closes oldG ki kj rank d (qd d) iz jz c0 rp anti kz pr dx dy hk sp yL with w|w
          · exact Or.inl w
          · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inl (packet.opposed_guard_triangle_closes ki kj rank d (qd d) hz kz tri bi hk sp yL
          (fun a=>y0 1 a) (fun a=>y0 2 a)))
    rcases closed with term|term|sized
    · obtain ⟨term⟩ := term
      obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
      exact ⟨τ,by simpa only [fa] using e⟩
    · let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
      have αp j : 0≤α j := by dsimp [α];split <;> grind only
      have αm : AwgnFieldProjection.finSum α=1 := by
        unfold α
        rw [AwgnFieldProjection.finSum_single (fun _=>1)]
      obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A i) B.F (B.am i) B.fm (fun j k=>Ne.symm (B.fa k i j)) B.fi
        (fun _=>α) (fun _=>αp) (fun _=>αm) φ hφ0 hφ1 term
      exact ⟨τ,by simpa only [fa] using e⟩
    · obtain ⟨sized⟩ := sized
      have e := sized.energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi φ hφ0 hφ1
      exact ⟨sized.σ,by simpa only [fa] using e⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure sh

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
