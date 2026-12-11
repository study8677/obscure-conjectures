import AWGNPhysicalDualPairNormalizer
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
/-- Unrotated data for exact balancing of two diverging pair mixtures. -/
def normalizedPhysicalPairPacket {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin 2→Fin d→R) (s : Nat→R) (α : Nat→Fin 2→R)
    (w : Nat→R) (e vM : Fin d→R) : Prop :=
  let F := fun t i=>orthogonalResidual (W t) (hW t) (Z t i)
  (∀ t i,0<α t i) ∧
  (∀ j,RealConverges (fun t=>w t*coordinates (F t) (α t) j) (vM j)) ∧
  RealConverges (fun t=>1/(w t*finSum (fun i=>α t i*centroidRawProfile (Z t i)))) 0 ∧
  (∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) ∧
  ∃ δ : Nat→R, (∀ t,0<δ t) ∧
    (∀ j,RealConverges (fun t=>δ t*(F t 0 j-F t 1 j)) (e j/dot e e)) ∧
    ∀ i,∃ N,∀ t,N≤t→0≤δ t/(w t*α t i) ∧ δ t/(w t*α t i)≤2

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
