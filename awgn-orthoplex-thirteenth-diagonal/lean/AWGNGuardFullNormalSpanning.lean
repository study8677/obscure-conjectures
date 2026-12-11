import AWGNFullTailAnyGuardFullSupportSix
import AWGNPreparedFamilyFullGuardPolarRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

theorem full_normal_guard_orthogonal_zero {h b : Nat}
    (H : Fin h→Fin (h+b)→R) (HI : CoordinateIndependent H)
    (D : Fin b→Fin (h+b)→R) (DI : CoordinateIndependent D)
    (orth : ∀ i j,dot (H i) (D j)=0) (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (x : Fin (h+b)→R) (xH : ∀ i,dot (H i) x=0) (xD : ∀ i,dot (D i) x=0) : x=(fun _=>0) := by
  obtain ⟨c,c0,xe,cross⟩ := ambient_full_polar_negative_cone H HI D DI orth off x xH
    (fun j=>by rw [xD];exact AwgnFieldToolkit.le_refl)
  exact vanishes_if_spanning_polar_orthogonal D c x xe xD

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
