import AWGNCompletionSquareRoot
import AWGNSevenDimensionalUniformSquare
import AWGNGeneralUpperPaper

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem seven_dimensional_all_scale_lower (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→∀ X : Fin 10→Fin 7→R,
      (∀ i,dot (X i) (X i)=1)→24-ε≤orderedTangentEnergy realExp s X := by
  obtain ⟨T,hT,H⟩ := seven_dimensional_uniform_square_lower ε he
  refine ⟨T*T,AwgnFieldToolkit.mul_pos hT hT,fun s hs X hX=>?_⟩
  have s0 : 0≤s := by have P:=AwgnFieldToolkit.mul_pos hT hT;grind
  obtain ⟨u,u0,eq⟩ := nonnegative_real_is_square s s0
  have Tu : T≤u := by
    by_cases B : T≤u
    · exact B
    · have P := AwgnFieldToolkit.mul_pos (show 0<T-u by grind) (show 0<T+u by grind)
      grind
  have G := H u Tu X hX
  rwa [eq] at G

theorem seven_dimensional_soft_optimum_limit
    (ρ : R) (hρ : @IsPackingCorrelation 10 7 ρ)
    (V : R→R) (hV : IsPaperSoftMinimum 3 4 ρ V) :
    LimitAtPositiveInfinity V 24 := by
  have rho : ρ=0 := paper_orthoplex_packing_unique 3 4 (by decide) ρ hρ
  subst ρ
  intro ε he
  obtain ⟨A,ha,H⟩ := seven_dimensional_all_scale_lower (ε/2) (by grind)
  obtain ⟨B,hb,J⟩ := paper_soft_upper_every_gap 3 4 (by decide) (by decide) 0 hρ V hV ε he
  have Eq : (4:R)*(((3:Nat):R)*((3:Nat):R)-((3:Nat):R))=24 := by grind
  rw [Eq] at J
  let M := 4*A/7
  have m0 : 0<M := by
    have Q := AwgnFieldToolkit.mul_pos (show 0<4*A by grind) (inverse_positive_of_positive (7:R) (by grind))
    dsimp [M]
    grind
  have M7 : M*7=4*A := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨M+B,by grind,fun s hs=>?_⟩
  have large : M≤s := by grind
  have sc := AwgnFieldToolkit.mul_le_mul_of_nonneg_right large (show 0≤(7:R) by grind)
  rw [M7] at sc
  have D : A≤(7:R)*s/4 := by grind
  obtain ⟨X,hu,hX⟩ := (hV s (by grind)).2
  have E := H ((7:R)*s/4) D X hu
  rw [centered_paper_energy_is_ordered_energy] at hX
  change orderedTangentEnergy realExp ((7:R)*s/4) X=V s at hX
  rw [hX] at E
  have G := J s (by grind)
  grind

/-- Eq. (34) is a published theorem and is an explicit hypothesis of this
interface, not an axiom added to the development. -/
theorem seven_dimensional_normalized_error_limit_of_published_transfer
    (ρ : R) (hρ : @IsPackingCorrelation 10 7 ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum 3 4 ρ V)
    (publishedTransfer : LimitAtPositiveInfinity (fun γ=>normalizedML γ-V γ) 0) :
    LimitAtPositiveInfinity normalizedML 24 :=
  limit_at_infinity_transfer V normalizedML 24
    (seven_dimensional_soft_optimum_limit ρ hρ V hV) publishedTransfer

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
