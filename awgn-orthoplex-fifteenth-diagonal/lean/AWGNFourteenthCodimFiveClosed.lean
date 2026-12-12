import AWGNTenthDiagonalClosed
import AWGNFourteenthAfterLastOldAbsorbsSpare

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent coordinates)



set_option maxHeartbeats 13500000 in
theorem fourteenth_diagonal_reduce_to_codim_six_or_seven {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining7 : FourteenthRemainingSeven r K φ)
    (remaining6 : FourteenthRemainingSix r K φ) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply fourteenth_diagonal_reduce_after_last_old_absorbs_spare hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining7:=remaining7) (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg h f hl hi key ω v σ ss B P dep q2 b2 yl
    i j d e ij de iz c cp re H jz b bp anti
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  rcases H.disjoint_activation_terminal q2 b2 hi e ij de c b cp bp iz jz re anti hk sp yl with ⟨⟨term⟩⟩|result
  · obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
      (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
    exact ⟨τ,by simpa only [key] using E⟩
  · let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
    have α0 j : 0≤α j := by dsimp [α];split <;> grind only
    have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    obtain ⟨τ,_,lower⟩ := one_macro_terminal_tangent_energy C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A i) B.F (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
      φ hφ0 hφ1 result
    exact ⟨τ,by simpa only [key] using lower⟩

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
