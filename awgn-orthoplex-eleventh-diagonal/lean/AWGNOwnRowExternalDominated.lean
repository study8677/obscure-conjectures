import AWGNOneSidedOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates dot_sub finSum finSum_scale finSum_nonneg finSum_le coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Retaining the sharp deficit after own-row projection is also possible
for an exterior axis; no assumption is made on the exterior owner's size. -/
theorem own_row_external_axis_dominated_relative {r a d : Nat}
    (E : Fin r→Fin d→R) (Ei : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (Y B : Fin d→R)
    (ρ : Fin r→Fin a) (α θ : Fin a→R) (N : Fin r→R)
    (K p s g LA : R) (p0 : 0≤p) (_s0 : 0≤s) (g0 : 0≤g) (la0 : 0≤LA)
    (a0 : ∀ i,0≤α i) (θ0 : ∀ i,0≤θ i) (θα : ∀ i,θ i≤α i) (a1 : finSum α=1)
    (upper : ∀ i,dot (X i) Y≤K)
    (own : ∀ j,N j≤LA*α (ρ j))
    (coef : ∀ j,realAbs (projectionCoefficients E Ei (coordinates X θ) j)≤p*N j)
    (xsharp : ∀ i,realAbs (dot B (X i))≤s*(K-dot (X i) Y))
    (gsharp : ∀ j,realAbs (dot B (E j))≤g*(K-dot (X (ρ j)) Y)) :
    let U := coordinates X α
    let U' := coordinates X θ
    let P := orthogonalResidual E Ei U'
    realAbs (dot B P)≤(s+p*LA*g*(r:R))*(K-dot U Y) := by
  intro U U' P
  let G := fun i=>K-dot (X i) Y
  let h := fun j=>projectionCoefficients E Ei U' j
  have g0' i : 0≤G i := by have T:=upper i;dsimp [G];grind only
  have mass : finSum (fun i=>α i*G i)=K-dot U Y := by
    have G' : (fun i=>α i*G i)=(fun i=>K*α i-α i*dot Y (X i)) := by
      funext i
      rw [dot_comm Y]
      dsimp [G]
      grind only
    rw [G',AwgnFieldProjection.finSum_sub,finSum_scale,a1,←dot_coordinates,dot_comm Y]
    grind only
  have P0 := mul_nonneg (mul_nonneg p0 la0) g0
  have each j : realAbs (h j*dot B (E j))≤p*LA*g*(α (ρ j)*G (ρ j)) := by
    have h₁ := le_trans (coef j) (mul_le_mul_of_nonneg_left (own j) p0)
    have h₂ := abs_product_of_caps (h j) (dot B (E j)) (p*(LA*α (ρ j))) (g*G (ρ j)) h₁ (gsharp j)
    grind only
  have count j : realAbs (h j*dot B (E j))≤p*LA*g*(K-dot U Y) := by
    have H := finite_sum_entry_le (fun i=>α i*G i) (fun i=>mul_nonneg (a0 i) (g0' i)) (ρ j)
    rw [mass] at H
    exact le_trans (each j) (mul_le_mul_of_nonneg_left H P0)
  have Z := abs_sum_of_caps _ _ count
  rw [finSum_const_real] at Z
  have X' i : realAbs (θ i*dot B (X i))≤s*(α i*G i) := by
    have A : realAbs (θ i)≤α i := by rw [show realAbs (θ i)=θ i by unfold realAbs; simp [θ0 i]];exact θα i
    have H := abs_product_of_caps (θ i) (dot B (X i)) (α i) (s*G i) A (xsharp i)
    grind only
  have Xb := abs_sum_of_caps _ _ X'
  rw [finSum_scale,mass,←dot_coordinates] at Xb
  have eq : dot B P=dot B U'-finSum (fun j=>h j*dot B (E j)) := by
    unfold P orthogonalResidual
    rw [dot_sub,dot_coordinates E (projectionCoefficients E Ei U') B]
  rw [eq]
  have A := realAbs_bounds (dot B U')
  have C := realAbs_bounds (finSum (fun j=>h j*dot B (E j)))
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
