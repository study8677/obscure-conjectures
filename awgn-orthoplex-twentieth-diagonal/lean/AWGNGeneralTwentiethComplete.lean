import AWGNTwentiethOuterFiveCodimFiveClosed
import AWGNTwentiethOuterSixLowerGivenRankSeven
import AWGNTwentiethOuterSevenDiagonalActualClosed
import AWGNTwentiethOuterCompleteEnergy
import AWGNTwentiethOuterRankNineComplete
import AWGNTwentiethRankTenComplete
import AWGNNineteenthAllButNine
import AWGNNineteenthRankNineComplete
import AWGNGeneralTwentiethUniformSquareGivenSequence
import AWGNGeneralTwentiethPaperLimitGivenUniform

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 10000000 in
theorem twentieth_diagonal_ordered_tangent_energy {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+16)→Fin (r+18)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twentieth_diagonal_outer_geometry_given_deletion hr X T K hT ht hk hu cap φ hφ0 hφ1
  · intro p hp hP
    rcases (show p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro Y U K' hU hUp hK hY cp ψ hψ0 hψ1
      exact nineteenth_diagonal_ordered_tangent_energy_given_nine hr Y U K' hU hUp hK hY cp ψ hψ0 hψ1
        (nineteenth_rank_nine_complete_d18 hr K' hK ψ hψ0 hψ1)
    · intro Y U K' hU hUp hK hY cp ψ hψ0 hψ1
      exact eighteenth_diagonal_ordered_tangent_energy_given_nine hr Y U K' hU hUp hK hY cp ψ hψ0 hψ1
        (eighteenth_rank_nine_complete_d18 hr K' hK ψ hψ0 hψ1)
    · intro Y U K' hU hUp hK hY cp ψ hψ0 hψ1
      exact seventeenth_diagonal_ordered_tangent_energy_given_eight hr Y U K' hU hUp hK hY cp ψ hψ0 hψ1
        (seventeenth_remaining_eight_complete hr K' hK ψ hψ0 hψ1)
    · intro Y U K' hU hUp hK hY cp ψ hψ0 hψ1
      exact sixteenth_diagonal_ordered_tangent_energy_given_eight hr Y U K' hU hUp hK hY cp ψ hψ0 hψ1
        (sixteenth_remaining_eight_complete hr K' hK ψ hψ0 hψ1)
    · exact fifteenth_diagonal_ordered_tangent_energy hr
    · exact fourteenth_diagonal_ordered_tangent_energy hr
    · exact thirteenth_diagonal_ordered_tangent_energy hr
    · exact twelfth_diagonal_ordered_tangent_energy hr
    · exact eleventh_diagonal_ordered_tangent_energy hr
    · exact tenth_diagonal_ordered_tangent_energy hr
    · exact ninth_diagonal_tangent_lower hr
    · exact eighth_diagonal_tangent_lower hr
    · exact seventh_diagonal_square_lower hr
    · exact sixth_diagonal_square_lower hr
    · exact fifth_diagonal_square_lower hr
    · exact fourth_diagonal_square_lower hr
  · exact twentieth_outer_rank_five_reduce_to_codim_six_or_seven hr K hk φ hφ0 hφ1
  · exact twentieth_outer_rank_six_ordered_tangent_energy_of_rank_seven hr K hk φ hφ0 hφ1
  · exact twentieth_outer_rank_seven_ordered_tangent_energy hr K hk φ hφ0 hφ1
  · exact twentieth_outer_remaining_eight_complete hr K hk φ hφ0 hφ1
  · exact twentieth_outer_rank_nine_complete_d18 hr K hk φ hφ0 hφ1
  · exact twentieth_rank_ten_complete_d20 hr K hk φ hφ0 hφ1

theorem twentieth_uniform_square_lower {r : Nat} (hr : 5≤r) : TwentiethUniformSquareLower r :=
  twentieth_diagonal_uniform_square_lower_given_sequence hr
    (fun X T K hT ht hk hu cap=>
      twentieth_diagonal_ordered_tangent_energy hr X T K hT ht hk hu cap realExp real_exp_nonnegative real_exp_tangent)

theorem twentieth_diagonal_soft_optimum_limit
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+20) (k+20) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k 20 ρ V) :
    LimitAtPositiveInfinity V (4*((k:R)*(k:R)-(k:R))) :=
  twentieth_diagonal_soft_optimum_limit_given_uniform k hk (twentieth_uniform_square_lower (by omega)) ρ hρ V hV

theorem twentieth_diagonal_error_limit_of_published_bound
    (k : Nat) (hk : 3≤k)
    (ρ : R) (hρ : @IsPackingCorrelation (k+k+20) (k+20) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k 20 ρ V)
    (A C : R) (hA : 0<A) (hC : 0≤C)
    (publishedBound : ∀ γ:R,A≤γ→realAbs (normalizedML γ-V γ)≤C/(((k+20:Nat):R)*γ)) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) :=
  twentieth_diagonal_error_limit_of_published_bound_given_uniform k hk (twentieth_uniform_square_lower (by omega))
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
