import AWGNOppositeRotationInterface

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates basisVec CoordinateIndependent codeGram matVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt mul_le_mul_of_nonneg_left)

theorem fixed_frame_residual_scale {n d : Nat} (E : Fin n→Fin d→R) (h : CoordinateIndependent E)
    (x : Fin d→R) (w : R) :
    orthogonalResidual E h (fun j=>w*x j)=fun j=>w*orthogonalResidual E h x j := by
  apply orthogonal_residual_unique _ _ _ _ (fun i=>w*projectionCoefficients E h x i)
  · rw [AwgnFieldProjection.coordinates_scale]
    funext j
    unfold orthogonalResidual
    grind only
  · intro i
    rw [dot_scale_right_real,orthogonal_residual_spec,AwgnFieldToolkit.mul_zero]

theorem moving_residual_eq_registered {n d : Nat} (E : Nat→Fin n→Fin d→R) (X : Nat→Fin d→R)
    (t : Nat) (h : CoordinateIndependent (E t)) :
    movingResidual E X t=orthogonalResidual (E t) h (X t) := by
  let A := codeGram (E t)
  have hA := independent_gram_trivial (E t) h
  have H : matVec (matrixInverse A hA) (fun i=>dot (E t i) (X t))=projectionCoefficients (E t) h (X t) := by
    apply matVec_injective A hA
    rw [matrix_inverse_right]
    exact (linearSolve_spec _ _ _).symm
  unfold movingResidual orthogonalResidual
  change (fun j=>X t j-coordinates (E t)
    (matVec (eventualInverse (fun t=>codeGram (E t)) t) (fun i=>dot (E t i) (X t))) j)=_
  rw [eventual_inverse_eq (fun t=>codeGram (E t)) t hA,H]

/-- Simultaneously straighten the limiting frame and preserve every bounded
normalized profile. The profiles used in the estimates stay in the original
coordinates; no claim about invariance of the L1 norm is needed. -/
theorem opposite_canonical_projection_inputs {m a : Nat}
    (E : Nat→Fin m→Fin (m+2)→R) (e0 : Fin m→Fin (m+2)→R)
    (hE : ∀ t,CoordinateIndependent (E t))
    (he : ∀ i j,RealConverges (fun t=>E t i j) (e0 i j))
    (s : Nat→R) (N : Nat→Fin m→R) (G C : R)
    (small : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (X : Nat→Fin a→Fin (m+2)→R) (w : Nat→Fin a→R) (v : Fin a→Fin (m+2)→R)
    (w0 : ∀ t i,0≤w t i)
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (M : Nat→Fin a→R)
    (wn : ∀ i,∃ b,RealConverges (fun t=>w t i*M t i) b)
    (cap : ∀ t i j,realAbs (axisDefect (E t) i j)≤G*(s t*N t i)*(s t*N t j))
    (mix : ∀ t l i,realAbs (dot (X t l) (E t i))≤C*(s t*N t i)*M t l) :
    ∃ Q : FixedOrthogonalMap (m+2),
      (∀ i j,RealConverges (fun t=>Q.run (E t i) j) (basisVec (Fin.castAdd 2 i) j)) ∧
      (∀ i (j : Fin m),Q.run (v i) (Fin.castAdd 2 j)=0) ∧
      (∀ i j,RealConverges (fun t=>w t i*orthogonalResidual (fun l=>Q.run (E t l))
        (fixed_map_preserves_frame_independence Q (E t) (hE t)) (Q.run (X t i)) j) (Q.run (v i) j)) := by
  classical
  have gh i j : RealConverges (fun t=>G*(s t*N t i)*(s t*N t j)) 0 := by
    have P := limit_mul _ _ _ _ (limit_const G) (small i)
    rw [AwgnFieldToolkit.mul_zero] at P
    have Q := limit_mul _ _ _ _ P (small j)
    rwa [AwgnFieldToolkit.zero_mul] at Q
  have gm i j : axisDefect e0 i j=0 := by
    apply frame_zero_limit_of_absolute_envelope _ _ _ _ (gh i j) ⟨0,fun t _=>cap t i j⟩
    exact limit_sub _ _ _ _ (limit_const (if i=j then (1:R) else 0)) (limit_dot _ _ _ _ (he i) (he j))
  have u i : dot (e0 i) (e0 i)=1 := by
    have H := gm i i
    unfold axisDefect at H
    rw [ite_eq_left rfl] at H
    grind only
  have oo i j (ne : i≠j) : dot (e0 i) (e0 j)=0 := by
    have H := gm i j
    unfold axisDefect at H
    rw [ite_eq_right ne] at H
    grind only
  obtain ⟨Q,hQ⟩ := orthonormal_axes_can_be_canonical e0 u oo
  have Y i j : RealConverges (fun t=>C*(s t*N t j)*(w t i*M t i)) 0 := by
    obtain ⟨b,hb⟩ := wn i
    have P := limit_mul _ _ _ _ (limit_const C) (small j)
    rw [AwgnFieldToolkit.mul_zero] at P
    have Q := limit_mul _ _ _ _ P hb
    rwa [AwgnFieldToolkit.zero_mul] at Q
  have Ycap t i j :
      realAbs (dot (E t j) (fun l=>w t i*X t i l))≤C*(s t*N t j)*(w t i*M t i) := by
    rw [dot_scale_right_real,site_abs_mul_nonnegative _ _ (w0 t i),dot_comm]
    have P := mul_le_mul_of_nonneg_left (mix t i j) (w0 t i)
    grind only
  have no i j : dot (e0 j) (v i)=0 :=
    frame_zero_limit_of_absolute_envelope _ _ _ (limit_dot _ _ _ _ (he j) (hv i)) (Y i j)
      ⟨0,fun t _=>Ycap t i j⟩
  have PR i := normalized_profile_limit_through_moving_frame E e0
    (fun t j=>w t i*X t i j) (v i) he (hv i)
    (fun t i j=>G*(s t*N t i)*(s t*N t j)) (fun t j=>C*(s t*N t j)*(w t i*M t i))
    gh (Y i) ⟨0,fun t _=>⟨cap t,Ycap t i⟩⟩
  refine ⟨Q,fun i j=>?_,fun i j=>?_,fun i j=>?_⟩
  · have P := Q.preserves_limits (fun t=>E t i) (e0 i) (he i) j
    rwa [hQ] at P
  · have H := Q.dot_preserve (e0 j) (v i)
    rw [hQ,dot_comm (basisVec (Fin.castAdd 2 j)),basis_dot,no] at H
    exact H
  · have H := Q.preserves_limits (movingResidual E (fun t j=>w t i*X t i j)) (v i) (PR i) j
    have eq : (fun t=>Q.run (movingResidual E (fun t j=>w t i*X t i j) t) j)=
        (fun t=>w t i*orthogonalResidual (fun l=>Q.run (E t l))
          (fixed_map_preserves_frame_independence Q (E t) (hE t)) (Q.run (X t i)) j) := by
      funext t
      rw [moving_residual_eq_registered _ _ t (hE t),fixed_frame_residual_scale,
        fixed_orthogonal_map_scale,fixed_map_preserves_residual]
    rwa [eq] at H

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
