import AWGNFreeOwnerResidualCoarse
import AWGNPhysicalDominatedOwnProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_le finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem physical_free_owner_charge {m n a r d : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (Z : CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (p : Fin r→Fin n) (hp : ∀ i j,p i=p j→i=j)
    (Ei : CoordinateIndependent (fun i=>W (p i)))
    (A : Fin a→CentroidBlock m) (α θ : Fin a→R) (i : Fin n) (no : ∀ j,i≠p j)
    (s H Q c : R) (s0 : 0≤s) (H0 : 0≤H) (Q0 : 0≤Q) (c0 : 0≤c)
    (α0 : ∀ i,0≤α i) (θ0 : ∀ i,0≤θ i) (dom : ∀ i,θ i≤c*α i) :
    let N := fun D=>centroidRawProfile (Z D)
    let E := fun i=>W (p i)
    let U := coordinates (fun i=>Z (A i)) θ
    let P := finSum (fun i=>α i*N (A i))
    (∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*N (o i)*N (o j)) →
    (∀ i j,realAbs (dot (Z (A i)) (W j))≤(Q*s)*N (A i)*N (o j)) →
    (H*(s*s))*finSum (fun i=>N (o i)*N (o i))≤1/2 →
    realAbs (dot (W i) (orthogonalResidual E Ei U))≤2*(c*Q*s*P)*N (o i) := by
  intro N E U P gc xc sm
  have Ns D : 0≤N D := centroid_raw_profile_nonneg _
  have Hs := mul_nonneg H0 (mul_nonneg s0 s0)
  have p0 := AwgnFieldProjection.finSum_nonneg (fun i=>α i*N (A i)) (fun i=>mul_nonneg (α0 i) (Ns _))
  have C0 := mul_nonneg (mul_nonneg (mul_nonneg c0 Q0) s0) p0
  have amt := fin_sum_injective_bound p hp (fun i=>N (o i)*N (o i)) (fun i=>mul_nonneg (Ns _) (Ns _))
  have sm' := le_trans (mul_le_mul_of_nonneg_left amt Hs) sm
  have raw := (weighted_source_profile W hW (fun i=>Z (A i)) θ (fun i=>N (A i)) (fun i=>N (o i))
    (Q*s) (H*(s*s)) (mul_nonneg Q0 s0) Hs θ0 (fun i=>Ns _) (fun i=>Ns _)
    gc sm xc i).1
  have U0 := finSum_le (fun j=>θ j*N (A j)) (fun j=>c*(α j*N (A j))) (fun j=>by
    have M := mul_le_mul_of_nonneg_right (dom j) (Ns (A j))
    grind only)
  rw [finSum_scale] at U0
  have raw' : realAbs (dot (W i) U)≤(c*Q*s*P)*N (o i) := by
    rw [dot_comm]
    exact le_trans raw (by
      have T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U0 (mul_nonneg Q0 s0)) (Ns (o i))
      dsimp [P] at *
      grind only)
  have cof := physical_dominated_own_projection_coefficients W Z o p hp Ei A α θ s H Q c
    s0 H0 Q0 c0 θ0 dom gc xc sm
  apply free_owner_residual_coarse E Ei U (W i) (fun j=>N (o (p j))) (N (o i))
    (H*(s*s)) (c*Q*s*P) (Ns _) Hs C0 (fun j=>Ns _) sm' raw'
  · intro j
    have H := gc i (p j)
    have E' : axisDefect W i (p j)= -(dot (W i) (W (p j))) := by simp [axisDefect,no j];grind only
    rw [E'] at H
    have T : realAbs (-(dot (W i) (W (p j))))=realAbs (dot (W i) (W (p j))) := by
      unfold realAbs
      split <;> split <;> grind only
    rw [T] at H
    dsimp [E]
    exact le_trans H (by grind only)
  · intro j
    have B := cof j
    exact le_trans B (by dsimp [P];grind only)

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
