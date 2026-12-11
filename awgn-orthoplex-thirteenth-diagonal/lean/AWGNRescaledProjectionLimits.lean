import AWGNPairWeightedProjection
import AWGNMixedScaleNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent basisVec finSum matVec finSum_single
  finSum_succ finSum_zero_size)

theorem canonical_head_axes_independent (m g : Nat) :
    CoordinateIndependent (fun i : Fin m=>(basisVec (Fin.castAdd g i) : Fin (m+g)→R)) := by
  intro w hw i
  have H := hw (Fin.castAdd g i)
  have E : (fun j : Fin m=>w j*basisVec (Fin.castAdd g j) (Fin.castAdd g i))=
      (fun j=>if j=i then w i else 0) := by
    funext j
    by_cases he : j=i
    · subst j; simp [basisVec] <;> grind
    · have ne : (Fin.castAdd g i : Fin (m+g))≠Fin.castAdd g j := by
        intro h
        exact he (Fin.ext (congrArg (fun a : Fin (m+g)=>a.val) h.symm))
      simp [basisVec,ne,he,AwgnFieldToolkit.mul_zero]
  change finSum (fun j : Fin m=>w j*basisVec (Fin.castAdd g j) (Fin.castAdd g i))=0 at H
  rwa [E,finSum_single] at H

theorem coordinates_single_scalar {d : Nat} (x : Fin d→R) (r : R) :
    coordinates (fun _ : Fin 1=>x) (fun _=>r)=fun j=>r*x j := by
  funext j
  unfold coordinates
  rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]

theorem scaled_orthogonal_residual {m d : Nat} (A : Fin m→Fin d→R)
    (h : CoordinateIndependent A) (x : Fin d→R) (r : R) :
    orthogonalResidual A h (fun j=>r*x j)=fun j=>r*orthogonalResidual A h x j := by
  have H := weighted_projection_residual_commute A h (fun _ : Fin 1=>x) (fun _=>r)
  rwa [coordinates_single_scalar,coordinates_single_scalar] at H

theorem limit_orthogonal_residual_at_normal {m d : Nat} (A : Nat→Fin m→Fin d→R)
    (A0 : Fin m→Fin d→R) (x : Nat→Fin d→R) (x0 : Fin d→R)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
    (hx : ∀ j,RealConverges (fun t=>x t j) (x0 j))
    (hi : ∀ t,CoordinateIndependent (A t)) (hi0 : CoordinateIndependent A0)
    (hn : ∀ i,dot (A0 i) x0=0) :
    ∀ j,RealConverges (fun t=>orthogonalResidual (A t) (hi t) (x t) j) (x0 j) := by
  have Z : projectionCoefficients A0 hi0 x0=fun _=>0 := by
    apply matVec_injective (AwgnFieldProjection.codeGram A0) (independent_gram_trivial _ hi0)
    have E := linearSolve_spec (AwgnFieldProjection.codeGram A0)
      (independent_gram_trivial _ hi0) (fun i=>dot (A0 i) x0)
    change matVec (AwgnFieldProjection.codeGram A0) (projectionCoefficients A0 hi0 x0)=_ at E
    rw [E]
    funext i
    simp [hn,matVec,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have H := limit_projection_coefficients A A0 x x0 hA hx hi hi0
  rw [Z] at H
  intro j
  have C := limit_finSum (fun t i=>projectionCoefficients (A t) (hi t) (x t) i*A t i j)
    (fun i=>0*A0 i j) (fun i=>limit_mul _ _ _ _ (H i) (hA i j))
  simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at C
  have P := limit_sub _ _ _ _ (hx j) C
  have E : x0 j-0=x0 j := by grind
  rwa [E] at P

theorem mixed_scale_projection_convergence {r m g : Nat}
    (A : Nat→Fin m→Fin (m+g)→R) (X : Nat→Fin r→Fin (m+g)→R)
    (w : Nat→Fin r→R) (v : Fin r→Fin (m+g)→R)
    (hi : ∀ t,CoordinateIndependent (A t))
    (ha : ∀ i j,RealConverges (fun t=>A t i j) (basisVec (Fin.castAdd g i) j))
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (hn : ∀ i j,dot (v i) (basisVec (Fin.castAdd g j))=0) :
    ∀ i j,RealConverges (fun t=>w t i*orthogonalResidual (A t) (hi t) (X t i) j) (v i j) := by
  intro i j
  have H := limit_orthogonal_residual_at_normal A (fun j=>basisVec (Fin.castAdd g j))
    (fun t l=>w t i*X t i l) (v i) ha (hv i) hi (canonical_head_axes_independent m g)
    (fun j=> (AwgnFieldProjection.dot_comm _ _).trans (hn i j)) j
  have E : (fun t=>orthogonalResidual (A t) (hi t) (fun l=>w t i*X t i l) j)=
      fun t=>w t i*orthogonalResidual (A t) (hi t) (X t i) j := by
    funext t
    exact congrFun (scaled_orthogonal_residual (A t) (hi t) (X t i) (w t i)) j
  rwa [E] at H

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
