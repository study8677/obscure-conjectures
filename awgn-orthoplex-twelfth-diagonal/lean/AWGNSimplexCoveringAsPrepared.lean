import AWGNPreparedTwoBlockRelativeScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def SimplexCompactCovering.asPrepared {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    (P : SimplexCompactCovering W W0 Z o good A s K S v id) (sp : ∀ t,0<s t) :
    PreparedBlockCrossBudget W Z o good s K S A P.α := by
  refine ⟨P.r,P.p,P.loc,P.po,P.h,P.e,(fun t=>s t*P.b t),(fun t=>s t*s t*P.coef t),P.e0,
    (fun t=>mul_nonneg (le_of_lt (sp t)) (P.b0 t)),(fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (P.coef0 t)),
    P.eL,?_,P.coefL,P.ext,P.axis,?_⟩
  · have eq t : s t*P.b t/s t=P.b t := by
      have H:=AwgnFieldToolkit.div_mul_cancel (a:=P.b t) (show s t≠0 by have X:=sp t;grind only)
      grind only
    simpa only [eq] using P.bL
  · intro t i
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (P.budget t i) (le_of_lt (sp t))
    simp only [id] at H
    have E : s t*((s t*P.coef t)*P.α t (P.loc i))=(s t*s t*P.coef t)*P.α t (P.loc i) := by grind only
    rw [E] at H
    exact H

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
