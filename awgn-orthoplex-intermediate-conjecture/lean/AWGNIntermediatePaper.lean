import AWGNIntermediateUniform
import AWGNGeneralFourthPaperLimit

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The paper's Eq. (30) optimum in the full intermediate orthoplex range.
The argument derives packing correlation zero and uses the two-sided
geometric squeeze, with the actual nγ/4 scale of Eq. (27). -/
theorem intermediate_soft_optimum_limit
    (k g : Nat) (hk : 3≤k) (hg : 1≤g)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+g) (k+g) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k g ρ V) :
    LimitAtPositiveInfinity V (4*((k:R)*(k:R)-(k:R))) := by
  have rho : ρ=0 := paper_orthoplex_packing_unique k g (by omega) ρ hρ
  subst ρ
  intro ε he
  obtain ⟨A,ha,H⟩ := intermediate_variational_squeeze_given_uniform k g hg (intermediate_uniform_square k g hk) (ε/2) (by grind)
  let n : R := ((k+g:Nat):R)
  have npos : 0<n := by
    have E := nat_real_le (show 1≤k+g by omega)
    dsimp [n]
    grind
  let M := 4*A/n
  have mp : 0<M := by
    have H := AwgnFieldToolkit.mul_pos (show 0<4*A by grind)
      (inverse_positive_of_positive n npos)
    dsimp [M]
    grind
  have Mn : M*n=4*A := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨M,mp,fun γ hγ=>?_⟩
  have S := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hγ (by grind : 0≤n)
  rw [Mn] at S
  have D : A≤n*γ/4 := by grind
  have G := H (n*γ/4) D
  obtain ⟨X,hX,U⟩ := G.2
  have Et := (hV γ (by grind)).1 X hX
  rw [centered_paper_energy_is_ordered_energy] at Et
  change V γ≤orderedTangentEnergy realExp (n*γ/4) X at Et
  obtain ⟨Y,hY,Ey⟩ := (hV γ (by grind)).2
  rw [centered_paper_energy_is_ordered_energy] at Ey
  change orderedTangentEnergy realExp (n*γ/4) Y=V γ at Ey
  have L := G.1 Y hY
  grind

/-- Conjecture 1 for every n=k+g, g≥1, invoking the original paper's already
proved Eq. (34) as a hypothesis for normalized exact ML error. -/
theorem intermediate_error_limit_of_published_bound
    (k g : Nat) (hk : 3≤k) (hg : 1≤g)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+g) (k+g) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k g ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(((k+g:Nat):R)*γ)) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) := by
  have hn : 0<((k+g:Nat):R) := by
    have E := nat_real_le (show 1≤k+g by omega)
    grind
  exact limit_at_infinity_transfer V normalizedML _ (intermediate_soft_optimum_limit k g hk hg ρ hρ V hV)
    (tail_bound_inv_positive_scale_yields_zero (fun γ=>normalizedML γ-V γ) _ A C hn hA hC publishedBound)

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
