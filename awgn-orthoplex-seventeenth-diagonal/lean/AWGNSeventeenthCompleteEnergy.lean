import AWGNSixteenthThreeHistoryLineComplete
import AWGNSixteenthTwoHistoryPlanePairReduction
import AWGNSixteenthSoleHighCoarseProfile
import AWGNSeventeenthRankEightAfterHeightHighFiveTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum OriginData IndexedRank VectorBlock orthogBlocks)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem seventeenth_last_profile_energy {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    {V : Fin (r+r+13)→Fin (r+15)→R} {L : List (VectorBlock R (r+15))}
    {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange (r+r+13))) (ho : L.Pairwise orthogBlocks)
    (reg : C.regularBlocks=[])
    (Z : Nat→Fin (r+r+13)→Fin (r+15)→R) (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    (U : Nat→R) (Up : ∀ t,0<U t)
    {ω : CentroidBlock (r+r+13)→R} {v : CentroidBlock (r+r+13)→Fin (r+15)→R}
    {h f : Nat} (key : f+h-8=r-2) (σ : Nat→Nat) (ss : StrictSteps σ)
    (B : LowFamilyLabelsAnyResidual (n:=r+7) (f:=f) (zdim:=8) (centroidBlocks C) ω v h)
    (P : VariableSimplexFrameAnyResidual (n:=r+7) (zdim:=8) (fun D=>D∈centroidBlocks C)
      (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l)
    (hh : h=11) (hb : B.b=3) (hq : B.q=4) (ha : B.a=4)
    (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) :
    ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
  let y := fun i j=>v (B.F i) j/ω (B.F i)
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  have count := B.height_count
  have target : B.q+(B.b+f)-4=r-2 := by omega
  have liftFamily {n0 : Nat} (pos : 0<n0+f)
      (W : DependentSizedSubtargetWitness n0 (fun D=>D∈centroidBlocks C)
        (fun t=>centroidCodeScaled Z U (σ t)) B.F (B.q+(B.b+f)-4)) :
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
    have e := dependent_family_subtarget_energy W.arity pos C full reg ho
      (fun t=>Z (σ (W.σ t)))
      (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
      (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
    exact ⟨W.σ,by simpa only [target] using e⟩
  have witness : ∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈centroidBlocks C)
      (fun t=>centroidCodeScaled Z U (σ t)) B.F (B.q+(B.b+f)-4)) := by
    rcases B.four_tail_exact_or_plane_eight ha (by omega) P hk sp y yL with w|w|w
    · exact w
    · obtain ⟨q,d,G,D,card,ρ,rs,⟨J⟩⟩ := w
      obtain ⟨a,⟨w⟩⟩ := J.exact_target_eight hk (fun t=>sp (ρ t))
        (fun i a=>limit_along_strict_steps _ _ (yL i a) ρ rs)
      have e : (q+d-1)+f=B.q+(B.b+f)-4 := by omega
      exact ⟨a,⟨e ▸ w.unbaseSampled ρ rs⟩⟩
    · obtain ⟨q,d,G,D,card,⟨J⟩⟩ := w
      have e : (q+d)+f=B.q+(B.b+f)-4 := by omega
      rcases J.exact_or_three_history_line_eight hk sp yL with result|⟨ρ,rs,r,d',U,U',sz,⟨T⟩⟩
      · obtain ⟨a,w⟩ := result
        exact ⟨a,e ▸ w⟩
      · have one : r+d'=1 := by omega
        obtain ⟨a,⟨w⟩⟩ := T.exact_with_one_spare_eight hk (fun t=>sp (ρ t))
          (fun i a=>limit_along_strict_steps _ _ (yL i a) ρ rs) one
        have e : 3+f=B.q+(B.b+f)-4 := by omega
        exact ⟨a,⟨e ▸ w.unbaseSampled ρ rs⟩⟩
  obtain ⟨a,⟨w⟩⟩ := witness
  have pos : 0<a+f := by
    obtain ⟨E,q,_,_,_,_,_⟩ := w.edges
    by_cases z : a+f=0
    · have az : a=0 := by omega
      have fz : f=0 := by omega
      subst a
      subst f
      have e0 : E=[] := by
        cases E with
        | nil => rfl
        | cons p _ => exact Fin.elim0 p.1
      rw [e0,List.length_nil] at q
      have ge : 5≤B.q+B.b := by omega
      have p : 0<(B.q+(B.b+0)-4)*((B.q+(B.b+0)-4)-1) := Nat.mul_pos (by omega) (by omega)
      omega
    · omega
  exact liftFamily pos w



private theorem seventeenth_small_height_split {h : Nat} (lo : 7≤h) (hi : ¬10≤h) :
    h=7∨h=8∨h=9 := by omega

private theorem seventeenth_small_q_7 {a b q : Nat}
    (count : a+b+q=7) (qlo : 2≤q) (qhi : q≤a) : q=2∨q=3 := by omega

private theorem seventeenth_small_b_7_2 {a b : Nat}
    (count : a+b+2=7) (qhi : 2≤a) : b=0∨b=1∨b=2∨b=3 := by omega

private theorem seventeenth_small_b_7_3 {a b : Nat}
    (count : a+b+3=7) (qhi : 3≤a) : b=0∨b=1 := by omega

private theorem seventeenth_small_q_8 {a b q : Nat}
    (count : a+b+q=8) (qlo : 2≤q) (qhi : q≤a) : q=2∨q=3∨q=4 := by omega

private theorem seventeenth_small_b_8_2 {a b : Nat}
    (count : a+b+2=8) (qhi : 2≤a) : b=0∨b=1∨b=2∨b=3∨b=4 := by omega

private theorem seventeenth_small_b_8_3 {a b : Nat}
    (count : a+b+3=8) (qhi : 3≤a) : b=0∨b=1∨b=2 := by omega

private theorem seventeenth_small_b_8_4 {a b : Nat}
    (count : a+b+4=8) (qhi : 4≤a) : b=0 := by omega

private theorem seventeenth_small_q_9 {a b q : Nat}
    (count : a+b+q=9) (qlo : 2≤q) (qhi : q≤a) : q=2∨q=3∨q=4 := by omega

private theorem seventeenth_small_b_9_2 {a b : Nat}
    (count : a+b+2=9) (qhi : 2≤a) : b=0∨b=1∨b=2∨b=3∨b=4∨b=5 := by omega

private theorem seventeenth_small_b_9_3 {a b : Nat}
    (count : a+b+3=9) (qhi : 3≤a) : b=0∨b=1∨b=2∨b=3 := by omega

private theorem seventeenth_small_b_9_4 {a b : Nat}
    (count : a+b+4=9) (qhi : 4≤a) : b=0∨b=1 := by omega

set_option maxHeartbeats 20000000 in
private theorem seventeenth_not_small_profile {h a b q : Nat}
    (hl : 7≤h) (count : a+b+q=h) (qlo : 2≤q) (qhi : q≤a) 
    (nonNineThreePairsThreeGuards : ¬(h=9 ∧ q=3 ∧ b=3))
    (nonNineFourOne : ¬(h=9 ∧ q=4 ∧ b=1))
    (nonNineThreeTwoGuards : ¬(h=9 ∧ q=3 ∧ b=2))
    (nonNineThreeLoneGuard : ¬(h=9 ∧ q=3 ∧ b=1))
    (nonNineTwoFiveGuards : ¬(h=9 ∧ q=2 ∧ b=5))
    (nonNineTwoThreeGuards : ¬(h=9 ∧ q=2 ∧ b=3))
    (nonNineTwoFourGuards : ¬(h=9 ∧ q=2 ∧ b=4))
    (nonNineTwoTwoGuards : ¬(h=9 ∧ q=2 ∧ b=2))
    (nonNineTwoLoneGuard : ¬(h=9 ∧ q=2 ∧ b=1))
    (nonFourGuards : ¬(h=8 ∧ q=2 ∧ b=4))
    (nonThreePairsTwoGuards : ¬(h=8 ∧ q=3 ∧ b=2))
    (nonThreeGuard : ¬(h=8 ∧ q=2 ∧ b=3))
    (nonThreeMacroLoneGuard : ¬(h=8 ∧ q=3 ∧ b=1))
    (nonNinePureFour : ¬(h=9 ∧ q=4 ∧ b=0))
    (nonNinePureThree : ¬(h=9 ∧ q=3 ∧ b=0))
    (nonTwoMacros : ¬(h=8 ∧ q=2 ∧ b=2))
    (nonPureThree : ¬(h=8 ∧ q=3 ∧ b=0))
    (nonFourPairs : ¬(h=8 ∧ q=4 ∧ b=0))
    (nonThreePairs : ¬(h=7 ∧ q=3 ∧ b=1))
    (nonThreeGuards : ¬(h=7 ∧ q=2 ∧ b=3))
    (nonTwoGuards : ¬(h=7 ∧ q=2 ∧ b=2))
    (nonPure : ¬(h=7 ∧ q=3 ∧ b=0))
    (narrow : h≤8 → ¬(q=2 ∧ b=1))
    (easy : ¬(q=2 ∧ b=0)) : 10≤h := by
  by_cases e : 10≤h
  · exact e
  · exfalso
    have ac := seventeenth_small_height_split hl e
    rcases ac with h7|h8|h9
    · have qc := seventeenth_small_q_7 (count.trans h7) qlo qhi
      rcases qc with q2|q3
      · have bc := seventeenth_small_b_7_2 (by simpa only [q2,h7] using count) (q2 ▸ qhi)
        rcases bc with b0|b1|b2|b3
        · exact easy ⟨q2,b0⟩
        · exact narrow (by rw [h7]; decide) ⟨q2,b1⟩
        · exact nonTwoGuards ⟨h7,q2,b2⟩
        · exact nonThreeGuards ⟨h7,q2,b3⟩
      · have bc := seventeenth_small_b_7_3 (by simpa only [q3,h7] using count) (q3 ▸ qhi)
        rcases bc with b0|b1
        · exact nonPure ⟨h7,q3,b0⟩
        · exact nonThreePairs ⟨h7,q3,b1⟩
    · have qc := seventeenth_small_q_8 (count.trans h8) qlo qhi
      rcases qc with q2|q3|q4
      · have bc := seventeenth_small_b_8_2 (by simpa only [q2,h8] using count) (q2 ▸ qhi)
        rcases bc with b0|b1|b2|b3|b4
        · exact easy ⟨q2,b0⟩
        · exact narrow (by rw [h8]; decide) ⟨q2,b1⟩
        · exact nonTwoMacros ⟨h8,q2,b2⟩
        · exact nonThreeGuard ⟨h8,q2,b3⟩
        · exact nonFourGuards ⟨h8,q2,b4⟩
      · have bc := seventeenth_small_b_8_3 (by simpa only [q3,h8] using count) (q3 ▸ qhi)
        rcases bc with b0|b1|b2
        · exact nonPureThree ⟨h8,q3,b0⟩
        · exact nonThreeMacroLoneGuard ⟨h8,q3,b1⟩
        · exact nonThreePairsTwoGuards ⟨h8,q3,b2⟩
      · have bc := seventeenth_small_b_8_4 (by simpa only [q4,h8] using count) (q4 ▸ qhi)
        exact nonFourPairs ⟨h8,q4,bc⟩
    · have qc := seventeenth_small_q_9 (count.trans h9) qlo qhi
      rcases qc with q2|q3|q4
      · have bc := seventeenth_small_b_9_2 (by simpa only [q2,h9] using count) (q2 ▸ qhi)
        rcases bc with b0|b1|b2|b3|b4|b5
        · exact easy ⟨q2,b0⟩
        · exact nonNineTwoLoneGuard ⟨h9,q2,b1⟩
        · exact nonNineTwoTwoGuards ⟨h9,q2,b2⟩
        · exact nonNineTwoThreeGuards ⟨h9,q2,b3⟩
        · exact nonNineTwoFourGuards ⟨h9,q2,b4⟩
        · exact nonNineTwoFiveGuards ⟨h9,q2,b5⟩
      · have bc := seventeenth_small_b_9_3 (by simpa only [q3,h9] using count) (q3 ▸ qhi)
        rcases bc with b0|b1|b2|b3
        · exact nonNinePureThree ⟨h9,q3,b0⟩
        · exact nonNineThreeLoneGuard ⟨h9,q3,b1⟩
        · exact nonNineThreeTwoGuards ⟨h9,q3,b2⟩
        · exact nonNineThreePairsThreeGuards ⟨h9,q3,b3⟩
      · have bc := seventeenth_small_b_9_4 (by simpa only [q4,h9] using count) (q4 ▸ qhi)
        rcases bc with b0|b1
        · exact nonNinePureFour ⟨h9,q4,b0⟩
        · exact nonNineFourOne ⟨h9,q4,b1⟩


set_option maxHeartbeats 20000000 in
theorem seventeenth_remaining_eight_complete {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    SeventeenthRemainingEight r K φ := by
  apply seventeenth_rank_eight_reduce_after_height_high_five_tail hr K hk φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin h f hl hi key σ ss B P nonHighFive nonHighSix nonTenThreeCoverFourRaw nonTenThreeCoverThreeRaw nonTenSixCompact nonTenFiveCompact nonTenThreeCoversOneRaw nonTenPureFive nonNineThreePairsThreeGuards nonNineFourOne nonNineThreeTwoGuards nonNineThreeLoneGuard nonNineTwoFiveGuards nonNineTwoThreeGuards nonNineTwoFourGuards nonNineTwoTwoGuards nonNineTwoLoneGuard nonFourGuards nonThreePairsTwoGuards nonThreeGuard nonThreeMacroLoneGuard nonNinePureFour nonTenPureFour nonNinePureThree nonTwoMacros nonPureThree nonFourPairs nonThreePairs nonThreeGuards nonTwoGuards nonPureRank nonPure narrow easy unsat dep pairs tri yL
  have count := B.height_count
  have min := B.min_count
  have qlo := B.multi
  have qhi : B.q≤B.a := by omega
  have low : 10≤h := seventeenth_not_small_profile hl count qlo qhi
    nonNineThreePairsThreeGuards nonNineFourOne nonNineThreeTwoGuards nonNineThreeLoneGuard
    nonNineTwoFiveGuards nonNineTwoThreeGuards nonNineTwoFourGuards nonNineTwoTwoGuards nonNineTwoLoneGuard
    nonFourGuards nonThreePairsTwoGuards nonThreeGuard nonThreeMacroLoneGuard nonNinePureFour nonNinePureThree
    nonTwoMacros nonPureThree nonFourPairs nonThreePairs nonThreeGuards nonTwoGuards nonPure narrow easy
  have E := d16_sole_high_coarse_profile count low hi qlo qhi unsat easy nonPureRank
    nonTenPureFour nonTenPureFive nonTenThreeCoversOneRaw nonTenFiveCompact nonTenSixCompact
    nonTenThreeCoverFourRaw nonTenThreeCoverThreeRaw nonHighFive nonHighSix
  have he : h=11 := congrArg Prod.fst E
  have ae : B.a=4 := congrArg (fun x=>x.2.1) E
  have be : B.b=3 := congrArg (fun x=>x.2.2.1) E
  have qe : B.q=4 := congrArg (fun x=>x.2.2.2) E
  exact seventeenth_last_profile_energy hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P he be qe ae yL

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
