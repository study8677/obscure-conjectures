import AWGNSingletonDiagonalProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)

theorem singleton_target_row_absorption
    (N g E s P LA C SF : R)
    (small : C*s*s*(N*N)≤1/2)
    (row : realAbs g≤(s+P*s*s*s*LA)*E+(C*P*s*s*s*SF)*N+C*s*s*N*(N*realAbs g)) :
    realAbs g≤2*((s+P*s*s*s*LA)*E+(C*P*s*s*s*SF)*N) := by
  have A := (realAbs_bounds g).1
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right small A
  grind

/-- Combining a balanced pair with its opposing singleton separates the
singleton-row correction into a term proportional to the singleton's new
weight, and an absolute additive term. -/
theorem degenerate_three_singleton_negative_error
    (gA gB u θ γ τ E L H s D N : R)
    (hθ : 0≤θ) (hγ : 0≤γ) (hτ : 0≤τ)
    (hE : θ*E≤L+γ*H)
    (hA : realAbs gA≤τ*E+N)
    (hB : realAbs gB≤L*H*s)
    (hu : realAbs u≤s*D) :
    realAbs ((θ*gA+γ*gB)*u)≤
      (τ*L+θ*N)*s*D+(τ*H+L*H*s)*s*(γ*D) := by
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hA hθ
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hB hγ
  have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hE hτ
  have tA := realAbs_bounds gA
  have tB := realAbs_bounds gB
  have tla := AwgnFieldToolkit.mul_le_mul_of_nonneg_left tA.2.1 hθ
  have tra := AwgnFieldToolkit.mul_le_mul_of_nonneg_left tA.2.2 hθ
  have tlb := AwgnFieldToolkit.mul_le_mul_of_nonneg_left tB.2.1 hγ
  have trb := AwgnFieldToolkit.mul_le_mul_of_nonneg_left tB.2.2 hγ
  have L₁ : realAbs (θ*gA+γ*gB)≤(τ*L+θ*N)+γ*(τ*H+L*H*s) :=
    multiscale_abs_of_box _ _ ⟨by grind,by grind⟩
  have U := abs_product_of_caps _ _ _ _ L₁ hu
  have F : ((τ*L+θ*N)+γ*(τ*H+L*H*s))*(s*D)=
      (τ*L+θ*N)*s*D+(τ*H+L*H*s)*s*(γ*D) := by grind
  rwa [F] at U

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
