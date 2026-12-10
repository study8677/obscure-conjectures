import AWGNSevenDimensionalPaperLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

/-- Matching geometric bounds with no minimizer, channel, or transfer hypothesis. -/
theorem seven_dimensional_variational_squeeze (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→
      (∀ X : Fin 10→Fin 7→R,(∀ i,dot (X i) (X i)=1)→
          24-ε≤orderedTangentEnergy realExp s X) ∧
      (∃ X : Fin 10→Fin 7→R,(∀ i,dot (X i) (X i)=1) ∧
          orderedTangentEnergy realExp s X≤24+ε) := by
  obtain ⟨A,hA,lower⟩ := seven_dimensional_all_scale_lower ε he
  obtain ⟨B,hB,upper⟩ := square_free_upper_uniform_budget_general 3 4 (by decide) ε he
  have E : (4:R)*(((3:Nat):R)*((3:Nat):R)-((3:Nat):R))=24 := by grind
  rw [E] at upper
  exact ⟨A+B,by grind,fun s hs=>⟨lower s (by grind),upper s (by grind)⟩⟩

theorem tail_bound_inv_seven_yields_zero (f : R→R) (A C : R) (hA : 0<A) (hC : 0≤C)
    (h : ∀ γ:R,A≤γ→realAbs (f γ)≤C/(7*γ)) :
    LimitAtPositiveInfinity f 0 := by
  intro ε he
  let B := A+C/(7*ε)+1
  have seven : 0<7*ε := AwgnFieldToolkit.mul_pos (by grind) he
  have pos : 0<1/(7*ε) := inverse_positive_of_positive _ seven
  have Cpos := AwgnFieldToolkit.mul_nonneg hC (AwgnFieldToolkit.le_of_lt pos)
  have Bpos : 0<B := by dsimp [B];grind
  have z : C/(7*ε)*(7*ε)=C := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨B,Bpos,fun γ hg=>?_⟩
  have p : 0<7*γ := AwgnFieldToolkit.mul_pos (by grind) (by grind)
  have H := h γ (by dsimp [B] at hg;grind)
  have P := AwgnFieldToolkit.mul_pos seven (show 0<γ-C/(7*ε) by dsimp [B] at hg;grind)
  have D := AwgnFieldToolkit.div_mul_cancel (a:=C) (show 7*γ≠0 by grind)
  have Q : C/(7*γ)<ε := by
    by_cases E : C/(7*γ)<ε
    · exact E
    · have M := AwgnFieldToolkit.mul_nonneg (show 0≤C/(7*γ)-ε by grind) (AwgnFieldToolkit.le_of_lt p)
      grind
  have W := realAbs_bounds (f γ)
  constructor <;> grind

/-- Seven-dimensional instance. Eq. (34)'s quantitative error statement
is an explicit premise; no receiver model axiom is introduced. -/
theorem seven_dimensional_error_24_of_published_bound
    (ρ : R) (hρ : @IsPackingCorrelation 10 7 ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum 3 4 ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(7*γ)) :
    LimitAtPositiveInfinity normalizedML 24 :=
  seven_dimensional_normalized_error_limit_of_published_transfer ρ hρ V normalizedML hV
    (tail_bound_inv_seven_yields_zero (fun γ=>normalizedML γ-V γ) A C hA hC publishedBound)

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
