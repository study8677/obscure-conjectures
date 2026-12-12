import AWGNPreparedTwoBlockRelativeScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)

def PreparedBlockCrossBudget.reindexCard {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A γ) (e : b=a) :
    PreparedBlockCrossBudget W Z o good s K S (fun i=>A (Fin.cast e i)) (fun t i=>γ t (Fin.cast e i)) := by
  cases e
  exact P

theorem PreparedBlockCrossBudget.zero_reindexCard {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A γ) (e : b=a)
    (zero : ∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W t (P.p k)) (P.hp t)
      (coordinates (fun i=>Z t (A i)) (γ t)) j) 0) (j : Fin d) :
    RealConverges (fun t=>orthogonalResidual (fun k=>W t ((P.reindexCard e).p k)) ((P.reindexCard e).hp t)
      (coordinates (fun i=>Z t (A (Fin.cast e i))) (fun i=>γ t (Fin.cast e i))) j) 0 := by
  cases e
  exact zero j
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
