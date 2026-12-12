import AWGNInversePerturbation

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_le finSum_scale finite_min matVec basisVec
  z_matrix_inverse_nonnegative)
local notation "R" => RatCompletion

theorem z_matrix_positive_barrier {n : Nat} (A : Fin n→Fin n→R) (w x : Fin n→R)
    (hz : ∀ i j, i≠j → A i j≤0) (hw : ∀ i, 0<w i)
    (hAw : ∀ i, 0<matVec A w i) (hAx : ∀ i, 0≤matVec A x i) : ∀ i, 0≤x i := by
  intro i
  by_cases H : 0≤x i
  · exact H
  exfalso
  let r : Fin n→R := fun j=>x j/w j
  have hr j : r j*w j=x j := AwgnFieldToolkit.div_mul_cancel (by have J := hw j; grind)
  have hri : r i<0 := by
    by_cases H' : r i<0
    · exact H'
    exfalso
    have E : 0≤r i := by grind
    have J := AwgnFieldToolkit.mul_nonneg E (AwgnFieldToolkit.le_of_lt (hw i))
    rw [hr] at J
    exact H J
  obtain ⟨k,hk⟩ := finite_min r i
  have hrk : r k<0 := by have J := hk i; grind
  have hrow : matVec A x k ≤ r k*matVec A w k := by
    unfold matVec
    rw [←finSum_scale]
    apply finSum_le
    intro j
    by_cases h : k=j
    · subst j
      have E := hr k
      grind
    · have hkj := hk j
      have hwj := AwgnFieldToolkit.le_of_lt (hw j)
      have hm := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hkj hwj
      rw [hr] at hm
      have hn : 0≤-A k j := by have J := hz k j h; grind
      have hb := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hm hn
      grind
  have hp := AwgnFieldToolkit.mul_pos (a:= -r k) (by grind) (hAw k)
  have h0 := hAx k
  grind

theorem pd_z_matrix_positive_barrier {n : Nat} (A : Fin n→Fin n→R)
    (hA : TrivialKernel A)
    (hp : ∀ v, (∃ i,v i≠0) → 0<AwgnFieldProjection.dot v (matVec A v))
    (hz : ∀ i j,i≠j → A i j≤0) :
    ∃ w : Fin n→R, (∀ i,0<w i) ∧ matVec A w=fun _=>1 := by
  let w := linearSolve A hA (fun _=>1)
  have hs : matVec A w=fun _=>1 := linearSolve_spec _ _ _
  have hn := z_matrix_inverse_nonnegative A w (fun _=>1) hp hz (fun _=>by grind) hs
  refine ⟨w,fun i=>?_,hs⟩
  by_cases H : 0<w i
  · exact H
  exfalso
  have hh := hn i
  have hwi : w i=0 := by grind
  have hr : matVec A w i≤0 := by
    unfold matVec
    apply AwgnFieldProjection.finSum_nonpos
    intro j
    by_cases e : i=j
    · subst j
      rw [hwi,AwgnFieldToolkit.mul_zero]
      exact AwgnFieldToolkit.le_refl
    · have hz' := hz i j e
      have hb := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hz' (hn j)
      rwa [AwgnFieldToolkit.zero_mul] at hb
  rw [hs] at hr
  have J : (1:R)≤0 := hr
  grind

theorem z_matrix_barrier_inverse_nonnegative {n : Nat} (A : Fin n→Fin n→R)
    (hA : TrivialKernel A) (w : Fin n→R)
    (hz : ∀ i j,i≠j → A i j≤0) (hw : ∀ i,0<w i)
    (hAw : ∀ i,0<matVec A w i) (i j : Fin n) :
    0≤matrixInverse A hA i j := by
  have hs := linearSolve_spec A hA (basisVec j)
  apply z_matrix_positive_barrier A w (linearSolve A hA (basisVec j)) hz hw hAw _ i
  intro k
  rw [hs]
  unfold basisVec
  split <;> grind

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
