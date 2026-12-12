import AWGNPhysicalDualConvexBalance
import AWGNDualProjectedZeroReceiver
import AWGNEnlargeOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

theorem orthogonal_residual_add_vectors {n d : Nat} (W : Fin n→Fin d→R)
    (h : CoordinateIndependent W) (X Y : Fin d→R) :
    orthogonalResidual W h (fun j=>X j+Y j)=
      (fun j=>orthogonalResidual W h X j+orthogonalResidual W h Y j) := by
  have H (X Y : Fin d→R) : (fun j=>X j+Y j)=vectorMix X Y 1 1 := by
    funext j
    unfold vectorMix
    grind only
  rw [H,orthogonal_residual_vector_mix,←H]

/-- Remove the two own-source collections before applying the full
projection. This preserves the exact zero and isolates crossed forcing
on the heavy rows, and only bounded forcing on the other rows. -/
theorem dual_own_rows_assembly {a b f d : Nat}
    (W : Fin ((a+b)+f)→Fin d→R) (hW : CoordinateIndependent W)
    (ha : CoordinateIndependent (fun i : Fin a=>W (triA i)))
    (hb : CoordinateIndependent (fun i : Fin b=>W (triB i)))
    (U V : Fin d→R)
    (zero : orthogonalResidual W hW (fun j=>U j+V j)=(fun _=>0)) :
    let A := fun i : Fin a=>W (triA i)
    let B := fun i : Fin b=>W (triB i)
    let P := orthogonalResidual A ha U
    let Q := orthogonalResidual B hb V
    let X := fun j=>P j+Q j
    let bH : Fin ((a+b)+f)→R := Fin.addCases
      (Fin.addCases (fun i=>dot (A i) Q) (fun i=>dot (B i) P)) (fun _=>0)
    let bF : Fin ((a+b)+f)→R := Fin.addCases (fun _=>0) (fun i=>dot (W (triF i)) X)
    (orthogonalResidual W hW X=(fun _=>0)) ∧
    (∀ i,dot (W i) X=bH i+bF i) ∧
    (∀ i,bH (triA i)=dot (A i) Q ∧ bF (triA i)=0) ∧
    (∀ i,bH (triB i)=dot (B i) P ∧ bF (triB i)=0) ∧
    (∀ i,bH (triF i)=0 ∧ bF (triF i)=dot (W (triF i)) X) := by
  intro A B P Q X bH bF
  have qa i : bH (triA i)=dot (A i) Q ∧ bF (triA i)=0 := by simp [bH,bF,triA]
  have qb i : bH (triB i)=dot (B i) P ∧ bF (triB i)=0 := by simp [bH,bF,triB]
  have c i : bH (triF i)=0 ∧ bF (triF i)=dot (W (triF i)) X := by simp [bH,bF,triF]
  refine ⟨?_,?_,qa,qb,c⟩
  · unfold X
    rw [orthogonal_residual_add_vectors]
    unfold P Q
    rw [orthogonal_residual_absorbs_source_rows W hW (triA (b:=b) (f:=f)) A ha (fun _=>rfl),
      orthogonal_residual_absorbs_source_rows W hW (triB (a:=a) (f:=f)) B hb (fun _=>rfl),
      ←orthogonal_residual_add_vectors]
    exact zero
  · have DR (v x y : Fin d→R) : dot v (fun j=>x j+y j)=dot v x+dot v y := by
      rw [dot_comm v,dot_add_left_real,dot_comm x,dot_comm y]
    have pa i : dot (W (triA i)) P=0 := orthogonal_residual_spec A ha U i
    have pb i : dot (W (triB i)) Q=0 := orthogonal_residual_spec B hb V i
    have splitA i : dot (W (triA i)) X=bH (triA i)+bF (triA i) := by
      unfold X
      rw [DR,pa,(qa i).1,(qa i).2]
      change 0+dot (A i) Q=dot (A i) Q+0
      grind only
    have splitB i : dot (W (triB i)) X=bH (triB i)+bF (triB i) := by
      unfold X
      rw [DR,pb,(qb i).1,(qb i).2]
    have splitF i : dot (W (triF i)) X=bH (triF i)+bF (triF i) := by
      rw [(c i).1,(c i).2,AwgnFieldToolkit.zero_add]
    intro i
    exact Fin.addCases (Fin.addCases splitA splitB) splitF i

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
