import AWGNSimplexSingletonReferenceBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 1900000 in
theorem eighth_nested_reference_frame {n d : Nat} (W : Fin n→Fin d→R) (a b c q : Fin d→R)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c) (qp : 0<dot q q)
    (ab : dot a b=0) (ac : dot a c=0) (bc : dot b c=0)
    (aq : dot a q=0) (bq : dot b q=0) (cq : dot c q=0)
    (wa : ∀ i,dot (W i) a=0) (wb : ∀ i,dot (W i) b=0)
    (wc : ∀ i,dot (W i) c=0) (wq : ∀ i,dot (W i) q=0) :
    ∃ E : Fin 4→Fin d→R,CoordinateIndependent E ∧ (∀ i j,dot (W i) (E j)=0) ∧
      (∀ j,E 0 j=a j/dot a a) ∧ E 1=c ∧ (∀ j,E 2 j=b j/dot b b) ∧ E 3=q := by
  let A := fun j=>(1/dot a a)*a j
  let B := fun j=>(1/dot b b)*b j
  let Q : Fin 1→Fin d→R := Fin.cases q (fun i : Fin 0=>Fin.elim0 i)
  let T : Fin 2→Fin d→R := Fin.cases B Q
  let U : Fin 3→Fin d→R := Fin.cases c T
  let E : Fin 4→Fin d→R := Fin.cases A U
  have A0 := inverse_positive_of_positive _ ap
  have B0 := inverse_positive_of_positive _ bp
  have AN : 0<dot A A := by
    dsimp [A]
    rw [dot_scale_left_real,dot_scale_right_real]
    exact mul_pos A0 (mul_pos A0 ap)
  have BN : 0<dot B B := by
    dsimp [B]
    rw [dot_scale_left_real,dot_scale_right_real]
    exact mul_pos B0 (mul_pos B0 bp)
  have Qi : CoordinateIndependent Q :=
    append_singleton_orthogonal_basis_general _ q (fun _ _ i=>Fin.elim0 i) qp (fun i=>Fin.elim0 i)
  have Ti : CoordinateIndependent T := append_singleton_orthogonal_basis_general Q B Qi BN
    (fun i=>Fin.cases (show dot B q=0 by dsimp [B];rw [dot_scale_left_real,bq,AwgnFieldToolkit.mul_zero])
      (fun i=>Fin.elim0 i) i)
  have Ui : CoordinateIndependent U := append_singleton_orthogonal_basis_general T c Ti cp
    (fun i=>Fin.cases (show dot c B=0 by dsimp [B];rw [dot_scale_right_real,dot_comm c b,bc,AwgnFieldToolkit.mul_zero])
      (fun i=>Fin.cases cq (fun i=>Fin.elim0 i) i) i)
  have Ei : CoordinateIndependent E := append_singleton_orthogonal_basis_general U A Ui AN
    (fun i=>Fin.cases (show dot A c=0 by dsimp [A];rw [dot_scale_left_real,ac,AwgnFieldToolkit.mul_zero])
      (fun i=>Fin.cases (show dot A B=0 by dsimp [A,B];rw [dot_scale_left_real,dot_scale_right_real,ab,
        AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero])
        (fun i=>Fin.cases (show dot A q=0 by dsimp [A];rw [dot_scale_left_real,aq,AwgnFieldToolkit.mul_zero])
          (fun i=>Fin.elim0 i) i) i) i)
  refine ⟨E,Ei,?_,?_,rfl,?_,rfl⟩
  · intro i j
    refine Fin.cases (show dot (W i) A=0 by dsimp [A];rw [dot_scale_right_real,wa,AwgnFieldToolkit.mul_zero])
      (fun j=>Fin.cases (wc i) (fun j=>Fin.cases (show dot (W i) B=0 by
        dsimp [B];rw [dot_scale_right_real,wb,AwgnFieldToolkit.mul_zero])
        (fun j=>Fin.cases (wq i) (fun j=>Fin.elim0 j) j) j) j) j
  · intro j;change A j=_;dsimp [A];grind only
  · intro j;change B j=_;dsimp [B];grind only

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
