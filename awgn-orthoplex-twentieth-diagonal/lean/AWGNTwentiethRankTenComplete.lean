import AWGNTwentiethD20LastProfileArithmetic
import AWGNTwentiethRankTenAfterTwoTailMixed
import AWGNTwentiethRankTenThreeTailEnergyAtSix
import AWGNTwentiethRankTenThreeTailEnergyAtSeven
import AWGNTwentiethRankTenThreeTailEnergyAtEight
import AWGNTwentiethRankTenFourTailEnergyAtSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum joinVectors dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)


set_option maxHeartbeats 8500000 in
theorem twentieth_rank_ten_complete_d20 {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    TwentiethRemainingTen r K φ := by
  apply twentieth_rank_ten_reduce_after_two_tail_mixed hr K hk φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin h f hl hi key σ ss B P
    gtwo gf g5slot gh12 gt4 glt gl4 gl3 g8c4 g3b g3a g4a g4b g5a g6a g5 g7 g8 g9 g6 g1 g2 unsat dep pairs tri yL
  have ht := B.height_count
  have lb := B.min_count
  have mq := B.multi
  have ar : B.a<10 := by omega
  have br : B.b<10 := by omega
  have qa : B.q≤B.a := by omega
  have qr : B.q<10 := by omega
  have ex : D20LastExclusions B.a B.b B.q h :=
    ⟨gtwo,gf,g5slot,gh12,gt4,glt,gl4,gl3,g8c4,g3b,g3a,g4a,g4b,g5a,g6a,g5,g7,g8,g9,g6,g1,g2⟩
  have ex' : D20LastExclusions B.a B.b B.q (B.a+B.b+B.q) := by rw [ht]; exact ex
  have sh := d20FiniteShape ⟨B.a,ar⟩ ⟨B.b,br⟩ ⟨B.q,qr⟩ mq qa unsat
    (by rw [ht];exact hl) (by rw [ht];exact hi) ex'
  rcases sh with ⟨ha,cq,h6|h7|h8⟩|⟨ha,h7⟩
  · exact twentieth_rank_ten_three_tail_energy_at_six hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P h6 ha yL
  · exact twentieth_rank_ten_three_tail_energy_at_seven hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P h7 ha cq yL
  · exact twentieth_rank_ten_three_tail_energy_at_eight hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P h8 ha cq yL
  · exact twentieth_rank_ten_four_tail_energy_at_seven hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss B P h7 ha yL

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
