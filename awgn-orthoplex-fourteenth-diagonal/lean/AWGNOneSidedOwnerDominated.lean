import AWGNOwnedGeometricProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates dot_sub finSum finSum_scale finSum_nonneg finSum_le coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- The cost of removing only the source group's own axes is proportional
to the pair deficit, irrespective of the receiver's profile or of any
other owner's scale. -/
theorem own_row_projection_dominated_relative_error {r a d : Nat}
    (E : Fin r→Fin d→R) (Ei : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (Y : Fin d→R)
    (ρ : Fin r→Fin a) (α θ : Fin a→R) (N : Fin r→R)
    (K p s LA : R) (p0 : 0≤p) (s0 : 0≤s) (la0 : 0≤LA)
    (a0 : ∀ i,0≤α i) (a1 : finSum α=1)
    (upper : ∀ i,dot (X i) Y≤K)
    (own : ∀ j,N j≤LA*α (ρ j))
    (coef : ∀ j,realAbs (projectionCoefficients E Ei (coordinates X θ) j)≤p*N j)
    (ysharp : ∀ j,realAbs (dot (E j) Y)≤s*(K-dot (X (ρ j)) Y)) :
    let U := coordinates X α
    let U' := coordinates X θ
    let P := orthogonalResidual E Ei U'
    realAbs (dot U' Y-dot P Y)≤p*LA*s*(r:R)*(K-dot U Y) := by
  intro U U' P
  let G := fun i=>K-dot (X i) Y
  let h := fun j=>projectionCoefficients E Ei U' j
  have g0 i : 0≤G i := by have T:=upper i;dsimp [G];grind only
  have mass : finSum (fun i=>α i*G i)=K-dot U Y := by
    have G' : (fun i=>α i*G i)=(fun i=>K*α i-α i*dot Y (X i)) := by
      funext i
      rw [dot_comm Y]
      dsimp [G]
      grind only
    rw [G',AwgnFieldProjection.finSum_sub,finSum_scale,a1,←dot_coordinates,dot_comm Y]
    grind only
  have P0 := mul_nonneg (mul_nonneg p0 la0) s0
  have each j : realAbs (h j*dot Y (E j))≤p*LA*s*(α (ρ j)*G (ρ j)) := by
    rw [dot_comm Y]
    have h₁ := le_trans (coef j) (mul_le_mul_of_nonneg_left (own j) p0)
    have h₂ := abs_product_of_caps (h j) (dot (E j) Y) (p*(LA*α (ρ j))) (s*G (ρ j)) h₁ (ysharp j)
    grind only
  have count j : realAbs (h j*dot Y (E j))≤p*LA*s*(K-dot U Y) := by
    have H := finite_sum_entry_le (fun i=>α i*G i) (fun i=>mul_nonneg (a0 i) (g0 i)) (ρ j)
    rw [mass] at H
    exact le_trans (each j) (mul_le_mul_of_nonneg_left H P0)
  have B := abs_sum_of_caps _ _ count
  rw [finSum_const_real] at B
  have eq : dot U' Y-dot P Y=finSum (fun j=>h j*dot Y (E j)) := by
    rw [dot_comm U' Y,dot_comm P Y]
    unfold P orthogonalResidual
    rw [dot_sub,dot_coordinates E (projectionCoefficients E Ei U') Y]
    grind only
  rw [eq]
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
