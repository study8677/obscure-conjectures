import AWGNEighteenthThreeHistorySingleActive
import AWGNEighteenthThreeHistoryPairActive
import AWGNEighteenthThreeHistoryAllActive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+9)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=9) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+9)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=9) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+9)→R}

set_option maxHeartbeats 17000000 in
theorem ThreeHistoryGuardState_d18.solve_d18
    {g budget : Nat} {K0 : 0≤K} {sp : ∀ t,0<s t}
    {yl : ∀ i t,RealConverges (fun k=>Z k (B.F i) t) (y i t)}
    (S : ThreeHistoryGuardState_d18 (P.guardContext_d18 y K0 sp yl) g budget)
    (marker : Fin B.q) (mz : (P.cov marker).pk.weight=0)
    (bp : 0<budget) :
    TwoHistoryGuardOutcome_d18 (P.guardContext_d18 y K0 sp yl) (budget-1) := by
  have target : 3+f-budget=2+f-(budget-1) := by omega
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rcases S.residual with h|⟨σ,ss,X,⟨w⟩⟩
    · exact .sized (3+g) (by omega) (by simpa only [target] using h)
    by_cases all : ∀ i,0<w.a i
    · exact .one (by simpa only [target] using S.all_active_terminal_d18 marker mz ss X w all)
    obtain ⟨i,ip⟩:=w.active
    have zero j (n : ¬0<w.a j) : w.a j=0 := by have q:=w.a0 j;grind only
    by_cases pair : ∃ j,j≠i ∧ 0<w.a j
    · obtain ⟨j,ji,jp⟩:=pair
      obtain ⟨k,kz⟩ : ∃ k,w.a k=0 := by
        apply Classical.byContradiction
        intro no
        exact all (fun k=>Classical.byContradiction (fun neg=>no ⟨k,zero k neg⟩))
      exact S.pair_active_terminal_d18 marker mz ss X w i j k (Ne.symm ji) ip jp kz
    · have off j (ne : j≠i) : w.a j=0 := zero j (fun h=>pair ⟨j,ne,h⟩)
      obtain ⟨e,lt,⟨T⟩⟩ := S.single_active_descend_d18 ss X w i ip off
      exact ih e lt T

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
