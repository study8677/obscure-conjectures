import AWGNFifteenthFiveCodimFiveClosed
import AWGNFifteenthSixLowerGivenRankSeven
import AWGNFifteenthSevenDiagonalActualClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem fifteenth_diagonal_ordered_tangent_energy {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+11)→Fin (r+13)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  exact fifteenth_diagonal_reduce_to_codim_five_six_or_seven hr X T K hT ht hk hu cap φ hφ0 hφ1
    (fifteenth_rank_five_reduce_to_codim_six_or_seven hr K hk φ hφ0 hφ1)
    (fifteenth_rank_six_ordered_tangent_energy_of_rank_seven hr K hk φ hφ0 hφ1)
    (fifteenth_rank_seven_ordered_tangent_energy hr K hk φ hφ0 hφ1)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
