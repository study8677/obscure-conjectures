import AWGNEighteenthRankNineAfterRankThreeTwoCoverMixed
import AWGNEighteenthThreeCoverFinalEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum joinVectors dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

private def D18LastExclusions (a b q h : Nat) : Prop :=
  (¬(a=3 ∧ q=2 ∧ 3≤b ∧ b≤5)) ∧ (¬(a=2 ∧ q=2 ∧ 4≤b ∧ b≤6)) ∧
  (¬(a=4 ∧ q+b=8)) ∧ (¬(a=4 ∧ q+b=7)) ∧ (¬(a=4 ∧ q+b=6)) ∧
  (¬(a=4 ∧ q+b=5)) ∧ (¬(a=5 ∧ 4≤q+b)) ∧ (¬(h=9 ∧ q=4 ∧ b=0)) ∧
  (¬(h=8 ∧ q=3 ∧ b=1)) ∧ (¬(h=8 ∧ q=2 ∧ b=2)) ∧
  (¬(h=8 ∧ q=3 ∧ b=0)) ∧ (¬(h=8 ∧ q=4 ∧ b=0)) ∧ (¬(h=7 ∧ q=2 ∧ b=2)) ∧
  (¬(a=6 ∧ b≤2 ∧ 3≤q+b)) ∧ (¬(a=7 ∧ b≤1 ∧ 3≤q+b)) ∧ (¬(a=8 ∧ b=0)) ∧
  (¬(h=7 ∧ q=3 ∧ b=0)) ∧ (h≤8 → ¬(q=2 ∧ b=1)) ∧ (¬(q=2 ∧ b=0))
instance (a b q h : Nat) : Decidable (D18LastExclusions a b q h) := by unfold D18LastExclusions; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem d18FiniteShape : ∀ a b q : Fin 9,
    2≤q.val → q.val≤a.val → a.val+b.val<9 → 8≤a.val+b.val+q.val →
    D18LastExclusions a.val b.val q.val (a.val+b.val+q.val) →
    a.val=3 ∧ q.val=3 ∧ b.val≤5 := by decide

private theorem d18ProfileArithmetic (a b q h : Nat) (ht : a+b+q=h)
    (lb : 2*q+b≤h) (u : a+b<9) : a<9 ∧ b<9 ∧ q≤a ∧ q<9 := by omega

private theorem d18ProfilePairHeight (a b q h : Nat) (ht : a+b+q=h)
    (ha : a=3) (hq : q=3) : h=2*q+b := by omega

set_option maxHeartbeats 8500000 in
theorem eighteenth_rank_nine_complete_d18 {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    EighteenthRemainingNine r K φ := by
  apply eighteenth_rank_nine_reduce_after_rank_three_two_cover_mixed_guards hr K hk φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P nonRankThreeTwo nonTwoTail nonFourEight nonFourSeven nonFourSix nonFourFive nonFiveTail
    nonNine nonLone nonTwoGuards nonThree nonFour non22 nonSixTail nonSevenTail nonPureRank nonPure narrow easy unsat dep pairs tri yL
  have ht:=B.height_count
  have lb:=B.min_count
  have mq:=B.multi
  obtain ⟨ar,br,qa,qr⟩ := d18ProfileArithmetic B.a B.b B.q h ht lb unsat
  have ex : D18LastExclusions B.a B.b B.q h :=
    ⟨nonRankThreeTwo,nonTwoTail,nonFourEight,nonFourSeven,nonFourSix,nonFourFive,nonFiveTail,
      nonNine,nonLone,nonTwoGuards,nonThree,nonFour,non22,nonSixTail,nonSevenTail,nonPureRank,nonPure,narrow,easy⟩
  have ex' : D18LastExclusions B.a B.b B.q (B.a+B.b+B.q) := by rw [ht]; exact ex
  have shape : B.a=3 ∧ B.q=3 ∧ B.b≤5 :=
    d18FiniteShape ⟨B.a,ar⟩ ⟨B.b,br⟩ ⟨B.q,qr⟩ mq qa unsat (by rw [ht]; exact hl) ex'
  have ht' := d18ProfilePairHeight B.a B.b B.q h ht shape.1 shape.2.1
  exact eighteenth_three_cover_rank_three_energy_d18 K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P
    shape.1 shape.2.1 shape.2.2 (pairs ht') yL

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
