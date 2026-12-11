import AWGNEighthTriangleRegularFirstDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 3900000 in
theorem regular_simplex_probe_rows_from_compact_densities {a h d : Nat}
    (X : Nat→Fin a→Fin d→R) (E : Fin h→Fin d→R) (ix : Fin h→Fin a)
    (z α : Nat→Fin a→R) (g : Nat→R)
    (_gp : ∀ t,0<g t) (_ap : ∀ t i,0<α t i)
    (uL : ∀ i j,RealConverges (fun t=>z t (ix i)*X t (ix i) j) (E i j))
    (small : ∀ i,RealConverges (fun t=>z t (ix i)/(g t*α t (ix i))) 0) :
    ∃ D : Nat→Fin h→Fin a→R,
      (∀ i j,RealConverges (fun t=>coordinates (X t) (D t i) j) (E i j)) ∧
      ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*α t j))≤C := by
  classical
  let D := fun t i j=>if j=ix i then z t j else (0:R)
  refine ⟨D,?_,?_⟩
  · intro i j
    have e t : D t i=(fun l=>if l=ix i then z t (ix i) else 0) := by
      funext l
      by_cases E : l=ix i
      · subst l;simp only [D,ite_true]
      · simp only [D,E,ite_false]
    have eq t := congrFun (singleton_probe_row_coordinates (X t) (ix i) (z t (ix i))) j
    simpa only [e,eq] using uL i j
  · intro i j
    by_cases E : j=ix i
    · subst j
      obtain ⟨C,Cp,bd⟩ := dual_global_positive_bound_of_convergence _ _ (small i)
      exact ⟨C,le_of_lt Cp,0,fun t _=>by simpa only [D,ite_true] using bd t⟩
    · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
      have K : D t i j/(g t*α t j)=0 := by simp only [D,E,ite_false];grind only
      rw [K]
      unfold realAbs
      split <;> grind only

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
