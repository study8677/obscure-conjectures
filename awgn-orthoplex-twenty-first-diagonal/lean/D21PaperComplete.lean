import D21GeneralSequentialLower
import AWGNGeneralTwentyFirstUniformSquareGivenSequence
import AWGNGeneralTwentyFirstPaperLimitGivenUniform

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem twenty_first_uniform (r : Nat) (hr : 5≤r) : TwentyFirstUniformSquareLower r := by
  apply twenty_first_diagonal_uniform_square_lower_given_sequence hr
  have eq : (r+19)+(r-2)=r+r+17 := by omega
  have G := AwgnD21.GeneralSequentialLower.sequential_tangent_lower (r+19) (r-2) (by omega)
  rw [eq] at G
  intro X T K hT ht hk hu cap
  exact G X T K hT ht hk hu cap realExp real_exp_nonnegative real_exp_tangent

theorem twenty_first_diagonal_soft_optimum_limit
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+21) (k+21) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k 21 ρ V) :
    LimitAtPositiveInfinity V (4*((k:R)*(k:R)-(k:R))) :=
  twenty_first_diagonal_soft_optimum_limit_given_uniform k hk
    (twenty_first_uniform (k+2) (by omega)) ρ hρ V hV

/-- Uses the analytic comparison bound Eq. (34) as a stated premise. -/
theorem twenty_first_diagonal_error_limit_of_published_bound
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+21) (k+21) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k 21 ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(((k+21:Nat):R)*γ)) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) :=
  twenty_first_diagonal_error_limit_of_published_bound_given_uniform k hk
    (twenty_first_uniform (k+2) (by omega)) ρ hρ V normalizedML hV A C hA hC publishedBound

end AwgnCompletion
