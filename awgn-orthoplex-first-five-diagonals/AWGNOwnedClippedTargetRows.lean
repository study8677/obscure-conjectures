import AWGNDegenerateThreeNegativeRows
import AWGNNearIdentity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)

/-- Every row belonging to the same heavy receiving block shares its
centroid deficit, but has its own source and receiver coordinates. -/
theorem owned_clipped_target_rows_absolute {b : Nat}
    (g h u : Fin b→R) (θ γ τ E L H s d N : R)
    (hθ : 0≤θ) (hγ : 0≤γ) (hτ : 0≤τ) (hE : θ*E≤L+γ*H)
    (hg : ∀ i,realAbs (g i)≤τ*E+N)
    (hh : ∀ i,realAbs (h i)≤L*H*s)
    (hu : ∀ i,realAbs (u i)≤s*d) :
    realAbs (finSum (fun i=>(θ*g i+γ*h i)*u i)) ≤
      (b:R)*(((τ*H+L*H*s)*s)*(γ*d)+(τ*L+θ*N)*s*d) := by
  let c := ((τ*H+L*H*s)*s)*(γ*d)+(τ*L+θ*N)*s*d
  let z := fun i=>(θ*g i+γ*h i)*u i
  have row i : realAbs (z i)≤c := by
    have J := degenerate_three_singleton_negative_error (g i) (h i) (u i) θ γ τ E L H s d N
      hθ hγ hτ hE (hg i) (hh i) (hu i)
    dsimp [z,c]
    grind only
  have A := AwgnFieldProjection.finSum_le (fun i=>z i) (fun _=>c) (fun i=>by
    have H := (realAbs_bounds (z i)).2.2
    have J := row i
    grind only)
  have B := AwgnFieldProjection.finSum_le (fun i=> -z i) (fun _=>c) (fun i=>by
    have H := (realAbs_bounds (z i)).2.1
    have J := row i
    grind only)
  have eq : finSum (fun _ : Fin b=>c)=(b:R)*c := finSum_constant c
  rw [eq] at A B
  have E : finSum (fun i=> -z i)= -(finSum z) := by
    have h : (fun i=> -z i)=(fun i=>(-1:R)*z i) := by funext i;grind only
    rw [h,AwgnFieldProjection.finSum_scale]
    grind only
  rw [E] at B
  exact multiscale_abs_of_box _ _ ⟨by dsimp [c,z] at B ⊢; grind only,A⟩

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
