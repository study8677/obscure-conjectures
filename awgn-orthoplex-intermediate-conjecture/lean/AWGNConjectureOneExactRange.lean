import AWGNIntermediatePaper

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The paper's exact (n,k) range. The soft minimization and optimum
packing correlation have their paper meanings via the labelled sphere.
The transfer premise is the paper's Corollary 2, Eq. (34). -/
theorem conjecture_one_exact_range
    (n k : Nat) (hn : 4≤n) (hk : 3≤k) (hkn : k≤n-1)
    (ρ : R) (hρ : @IsPackingCorrelation ((k+k)+(n-k)) (k+(n-k)) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k (n-k) ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/((n:R)*γ)) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) := by
  have hg : 1≤n-k := by omega
  have nEq : k+(n-k)=n := by omega
  have key : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(((k+(n-k):Nat):R)*γ) := by
    rw [nEq]
    exact publishedBound
  exact intermediate_error_limit_of_published_bound k (n-k) hk hg ρ hρ V normalizedML hV A C hA hC key

end AwgnCompletion
