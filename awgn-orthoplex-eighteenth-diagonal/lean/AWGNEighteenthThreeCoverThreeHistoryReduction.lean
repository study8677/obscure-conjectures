import AWGNEighteenthThreeCoverThirdProperSupport
import AWGNEighteenthThirdPairTerminal
import AWGNEighteenthThreeHistoryGuardResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem LowFamilyLabelsAnyResidual.three_cover_three_history_reduction_d18
    {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+9)→R}
    (B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=9) base ω v h)
    (hq : B.q=3) (pairs : ∀ i,B.k i=1) (ha : B.a=3) (cap : B.b≤5)
    {Z : Nat→CentroidBlock m→Fin (n+9)→R} {s : Nat→R} {K : R}
    (P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=9) (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+9)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    TwoHistoryGuardOutcome_d18 (P.guardContext_d18 y K0 sp yl) (5-B.b) ∨
    ∃ (e : Nat), e+2≤B.b ∧ ∃ marker : Fin B.q,(P.cov marker).pk.weight=0 ∧
      Nonempty (ThreeHistoryGuardState_d18 (P.guardContext_d18 y K0 sp yl) e (6-B.b)) := by
  rcases B.three_cover_third_proper_support_reduction_d18 hq pairs ha cap P K0 sp y yl with win|
    ⟨e,j,le,marker,T,σ,ss,X,Y,w,support,zero⟩
  · exact Or.inl win
  rcases w.third_proper_support_masks support zero with both|left|right|last
  · exact Or.inl (by
      have t:=T.third_pair_retain_ordinary_d18 ss X Y w both.1 both.2.1 both.2.2
      simpa only [show 6-B.b-1=5-B.b by omega] using t)
  · exact Or.inl (by
      have t:=T.third_pair_retain_history_d18 ss X Y w left.2.2 (Or.inl ⟨left.1,left.2.1⟩)
      simpa only [show 6-B.b-1=5-B.b by omega] using t)
  · exact Or.inl (by
      have t:=T.third_pair_retain_history_d18 ss X Y w right.2.2 (Or.inr ⟨right.1,right.2.1⟩)
      simpa only [show 6-B.b-1=5-B.b by omega] using t)
  · obtain ⟨g,lt,U⟩ := T.third_bare_activates_d18 ss X Y w last.1 last.2.1 last.2.2
    exact Or.inr ⟨g,(by omega),T.marker,T.marker_zero,U⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError m!"unexpected axiom {a}"
      n := n+1
  logInfo m!"audited {n} local declarations"
