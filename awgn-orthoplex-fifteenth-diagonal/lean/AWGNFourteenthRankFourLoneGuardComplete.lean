import AWGNFourteenthRankFourLoneGuardAfterMixedPairComplete
import AWGNFourteenthRankFourLoneGuardInitialUntilMixedPair
import AWGNFourteenthThreeLowPureRoutesSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 12000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=1) (hh : h=8)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  rcases B.rank_four_lone_guard_initial_until_mixed_pair hq hb hh count P K0 sp y yl with done|⟨i,d,r,rp,iz,opp⟩
  · exact done
  let j0 : Fin B.q := Fin.cast hq.symm (0:Fin 3)
  let j1 : Fin B.q := Fin.cast hq.symm (1:Fin 3)
  have ne : j0≠j1 := fun e=>(by decide : (0:Fin 3)≠1) (Fin.ext (congrArg (fun i : Fin B.q=>i.val) e))
  have spare : ∃ j : Fin B.q,i≠j := by
    by_cases e : i=j0
    · exact ⟨j1,fun h=>ne (e.symm.trans h)⟩
    · exact ⟨j0,e⟩
  obtain ⟨j,ij⟩ := spare
  obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ij
  have rk := B.three_tail_rank_exact count hq i j k ij (Ne.symm ki) (Ne.symm kj)
  have hc := B.height_count
  exact Or.inr (B.rank_four_lone_guard_after_mixed_pair_complete i j k ij (Ne.symm ki) (Ne.symm kj)
    d (by omega) P K0 sp y yl r rp iz opp)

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
