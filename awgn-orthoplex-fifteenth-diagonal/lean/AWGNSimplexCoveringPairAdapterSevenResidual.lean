import AWGNSimplexCoveringCompact
import AWGNPairCoveringOverlapScoresUniversalResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def simplex_covering_from_opposite_pair_sevenResidual {m n : Nat}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+7)→R} {τ : Nat→Nat}
    (P : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v τ)
    (r : R) (op : ∀ j,v (A 1) j= -(r*v (A 0) j)) :
    SimplexCompactCovering W W0 Z o good A s K S v τ := by
  refine ⟨P.r,P.p,P.loc,P.po,P.cover,P.h,P.α,P.ap,P.am,P.major,P.major0,P.majorN,P.majorL,
    P.e,P.b,P.coef,P.e0,P.eL,P.b0,P.bL,P.coef0,P.coefL,P.budget,P.ext,P.axis,
    P.weight,P.val,P.weight0,P.weightL,P.valL,P.mass,P.Wval,?_⟩
  intro i
  refine Fin.cases P.Aval (fun j=>?_) i
  have J : j.succ=(1:Fin 2) := Fin.ext (by change j.val+1=1;have h:=j.isLt;omega)
  rw [J,show v (A 1)=(fun j=>(-r)*v (A 0) j) by funext j;rw [op];grind only,
    dot_scale_left_real,P.Aval,AwgnFieldToolkit.mul_zero]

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
