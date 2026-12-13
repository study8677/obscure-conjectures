import AWGNEighteenthRankNineComplete
import AWGNGeneralEighteenthPaperLimitGivenNine

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem eighteenth_diagonal_soft_optimum_limit
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+18) (k+18) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k 18 ρ V) :
    LimitAtPositiveInfinity V (4*((k:R)*(k:R)-(k:R))) :=
  eighteenth_diagonal_soft_optimum_limit_given_nine k hk
    (fun K φ hK hp hq=>eighteenth_rank_nine_complete_d18 (by omega) K hK φ hp hq) ρ hρ V hV

theorem eighteenth_diagonal_error_limit_of_published_bound
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+18) (k+18) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k 18 ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(((k+18:Nat):R)*γ)) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) :=
  eighteenth_diagonal_error_limit_of_published_bound_given_nine k hk
    (fun K φ hK hp hq=>eighteenth_rank_nine_complete_d18 (by omega) K hK φ hp hq)
    ρ hρ V normalizedML hV A C hA hC publishedBound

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
