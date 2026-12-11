import AWGNOwnRowExternalDominated
import AWGNMultiscaleDeficitLimits
import AWGNThreeBlockRescaledSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates dot_sub finSum finSum_scale finSum_nonneg finSum_le coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Retaining the sharp deficit after own-row projection is also possible
for an exterior axis; no assumption is made on the exterior owner's size. -/
theorem own_row_external_axis_scaled_dominated_relative {r a d : Nat}
    (E : Fin r→Fin d→R) (Ei : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (Y B : Fin d→R)
    (ρ : Fin r→Fin a) (α θ : Fin a→R) (N : Fin r→R)
    (K p s g LA c : R) (p0 : 0≤p) (_s0 : 0≤s) (g0 : 0≤g) (la0 : 0≤LA)
    (a0 : ∀ i,0≤α i) (θ0 : ∀ i,0≤θ i) (θα : ∀ i,θ i≤c*α i) (a1 : finSum α=1)
    (upper : ∀ i,dot (X i) Y≤K)
    (own : ∀ j,N j≤LA*α (ρ j))
    (coef : ∀ j,realAbs (projectionCoefficients E Ei (coordinates X θ) j)≤p*N j)
    (xsharp : ∀ i,realAbs (dot B (X i))≤s*(K-dot (X i) Y))
    (gsharp : ∀ j,realAbs (dot B (E j))≤g*(K-dot (X (ρ j)) Y)) :
    let U := coordinates X α
    let U' := coordinates X θ
    let P := orthogonalResidual E Ei U'
    realAbs (dot B P)≤(c*s+p*LA*g*(r:R))*(K-dot U Y) := by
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
  have X' i : realAbs (θ i*dot B (X i))≤(c*s)*(α i*G i) := by
    have A : realAbs (θ i)≤c*α i := by rw [show realAbs (θ i)=θ i by unfold realAbs; simp [θ0 i]];exact θα i
    have H := abs_product_of_caps (θ i) (dot B (X i)) (c*α i) (s*G i) A (xsharp i)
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

/-- A crossed owner row sees at most the two-macro deficit divided by
its original own barycentric weight, even if the two pairs have very
different scales. The proof uses no positive lower bound on either family. -/
theorem crossed_group_rhs_deficit_charge {a b d : Nat}
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R)
    (α : Fin a→R) (β : Fin b→R) (K C : R) (Y : Fin d→R) (W : Fin a→Fin d→R)
    (αp : ∀ i,0<α i) (β0 : ∀ i,0≤β i) (αm : finSum α=1) (βm : finSum β=1)
    (C0 : 0≤C) (cap : ∀ i j,dot (A i) (B j)≤K)
    (rhs : ∀ i,realAbs (dot (W i) Y)≤C*(K-dot (A i) (coordinates B β))) :
    let gap := K-dot (coordinates A α) (coordinates B β)
    (0≤gap) ∧ ∀ i,realAbs (dot (W i) Y)≤(C*gap)/α i := by
  intro gap
  let g := fun i=>K-dot (A i) (coordinates B β)
  have g0 i : 0≤g i := by
    have H := centroid_dot_cap B β (A i) K βm β0 (fun j=>by rw [dot_comm];exact cap i j)
    rw [dot_comm] at H
    dsimp [g]
    grind only
  have weights : finSum (fun i=>α i*g i)=gap := by
    have E : (fun i=>α i*g i)=(fun i=>K*α i-α i*dot (coordinates B β) (A i)) := by
      funext i
      dsimp [g]
      rw [dot_comm (A i)]
      grind only
    rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,αm,←dot_coordinates,dot_comm (coordinates B β)]
    dsimp [gap]
    grind only
  have a0 i := le_of_lt (αp i)
  have G := finSum_nonneg (fun i=>α i*g i) (fun i=>mul_nonneg (a0 i) (g0 i))
  rw [weights] at G
  refine ⟨G,fun i=>?_⟩
  have E := finite_sum_entry_le (fun i=>α i*g i) (fun i=>mul_nonneg (a0 i) (g0 i)) i
  rw [weights] at E
  have H := mul_le_mul_of_nonneg_left E C0
  have T := mul_le_mul_of_nonneg_left (rhs i) (a0 i)
  have D := AwgnFieldToolkit.div_mul_cancel (a:=C*gap) (show α i≠0 by have J:=αp i;grind only)
  apply positive_scale_le_cancel (αp i)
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
