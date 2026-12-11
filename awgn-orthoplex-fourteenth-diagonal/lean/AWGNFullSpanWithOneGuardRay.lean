import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNOneSidedMacroLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnFieldToolkit (le_of_lt mul_nonneg div_mul_cancel)

/-- If the missing direction is orthogonal to all retained normals and adding
it makes a full span, a polar vector perpendicular to the retained normals is
a nonpositive multiple of that last direction. -/
theorem full_span_with_one_guard_polar_ray {d n e q : Nat} (arity : Fin q→Nat)
    (W : Fin n→Fin d→R) (E : Fin e→Fin d→R)
    (B : (i : Fin q)→Fin (arity i+1)→Fin d→R) (G : Fin d→R)
    (gp : 0<dot G G)
    (ogw : ∀ i,dot (W i) G=0) (oge : ∀ i,dot (E i) G=0)
    (ogb : ∀ i j,dot (B i j) G=0)
    (span : ∀ x : Fin d→R,(∀ i,dot (W i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (B i j) x=0)→dot G x=0→x=(fun _=>0))
    (x : Fin d→R) (xw : ∀ i,dot (W i) x=0) (xe : ∀ i,dot (E i) x=0)
    (xb : ∀ i j,dot (B i j) x=0) (xg : dot G x≤0) :
    ∃ c:R,c≤0 ∧ x=(fun j=>c*G j) := by
  let c := dot G x/dot G G
  have cn : c≤0 := by
    have E := mul_nonneg (show 0≤ -dot G x by grind only)
      (le_of_lt (inverse_positive_of_positive _ gp))
    dsimp [c]
    grind only
  let y := fun j=>x j+(-c)*G j
  have Q (D : Fin d→R) : dot D y=dot D x+(-c)*dot D G := by
    unfold y
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real]
  have yw i : dot (W i) y=0 := by rw [Q,xw,ogw,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  have ye i : dot (E i) y=0 := by rw [Q,xe,oge,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  have yb i j : dot (B i j) y=0 := by rw [Q,xb,ogb,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  have yn : c*dot G G=dot G x := div_mul_cancel (show dot G G≠0 by grind only)
  have yg : dot G y=0 := by rw [Q,←yn];grind only
  refine ⟨c,cn,?_⟩
  funext j
  have J := congrFun (span y yw ye yb yg) j
  change x j+(-c)*G j=0 at J
  grind only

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
