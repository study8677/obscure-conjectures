import AWGNWeightedFrameProjectionSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le finSum_nonneg finSum_scale finSum_add)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- If a triangle owns two rows, its gap may appear twice. An owner map
with arbitrary multiplicity is safe at the cost of the fixed row count. -/
theorem owner_weighted_sum_bound {n k : Nat} (ρ : Fin n→Fin k)
    (N : Fin n→R) (β D : Fin k→R) (L : R)
    (l0 : 0≤L) (b0 : ∀ i,0≤β i) (d0 : ∀ i,0≤D i)
    (h : ∀ j,N j≤L*β (ρ j)) :
    finSum (fun j=>N j*D (ρ j))≤((n:R)*L)*finSum (fun i=>β i*D i) := by
  let U := finSum (fun i=>β i*D i)
  have S j : N j*D (ρ j)≤L*U := by
    have A := mul_le_mul_of_nonneg_right (h j) (d0 (ρ j))
    have B := finite_sum_entry_le (fun i=>β i*D i) (fun i=>mul_nonneg (b0 i) (d0 i)) (ρ j)
    have C := mul_le_mul_of_nonneg_left B l0
    change L*(β (ρ j)*D (ρ j))≤L*U at C
    grind only
  have H := finSum_le _ _ S
  rw [finSum_const_real] at H
  grind only

theorem multiscale_owned_target_group_budget {n k : Nat} (ρ : Fin n→Fin k)
    (N z : Fin n→R) (β D : Fin k→R) (a b c L : R)
    (n0 : ∀ i,0≤N i) (β0 : ∀ i,0≤β i) (d0 : ∀ i,0≤D i)
    (a0 : 0≤a) (l0 : 0≤L)
    (hscale : ∀ i,N i≤L*β (ρ i))
    (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hrow : ∀ i,realAbs (z i)≤a*D (ρ i)+b*N i+c*N i*weightedMagnitude N z) :
    weightedMagnitude N z≤2*(a*((n:R)*L)*finSum (fun i=>β i*D i)+b*finSum (fun i=>N i*N i)) := by
  have H := multiscale_block_row_absorption N z (fun i=>a*D (ρ i)+b*N i) c n0 hsmall hrow
  have J := owner_weighted_sum_bound ρ N β D L l0 β0 d0 hscale
  have Q := mul_le_mul_of_nonneg_left J a0
  have F : (fun i=>N i*(a*D (ρ i)+b*N i))=
      (fun i=>a*(N i*D (ρ i))+b*(N i*N i)) := by funext i;grind only
  rw [F,finSum_add,finSum_scale,finSum_scale] at H
  grind only

/-- Bound the cross-row contribution to a Gram solve without assuming
there is one row per centroid block. -/
theorem owned_source_gram_sum {r a : Nat} (ρ : Fin r→Fin a)
    (N z H : Fin r→R) (α D : Fin a→R) (p g L : R)
    (p0 : 0≤p) (g0 : 0≤g) (l0 : 0≤L)
    (α0 : ∀ i,0≤α i) (d0 : ∀ i,0≤D i)
    (bal : ∀ i,N i≤L*α (ρ i))
    (zg : ∀ i,realAbs (z i)≤p*N i)
    (hg : ∀ i,realAbs (H i)≤g*D (ρ i)) :
    realAbs (finSum (fun i=>H i*z i))≤
      (g*p)*((r:R)*L)*finSum (fun i=>α i*D i) := by
  have H := abs_sum_of_caps (fun i=>H i*z i)
    (fun i=>(g*p)*(N i*D (ρ i))) (fun i=>by
      have J := abs_product_of_caps (H i) (z i) (g*D (ρ i)) (p*N i) (hg i) (zg i)
      have E : (g*D (ρ i))*(p*N i)=(g*p)*(N i*D (ρ i)) := by grind only
      rwa [E] at J)
  rw [finSum_scale] at H
  have J := mul_le_mul_of_nonneg_left (owner_weighted_sum_bound ρ N α D L l0 α0 d0 bal)
    (mul_nonneg g0 p0)
  exact le_trans H (by grind only)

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
