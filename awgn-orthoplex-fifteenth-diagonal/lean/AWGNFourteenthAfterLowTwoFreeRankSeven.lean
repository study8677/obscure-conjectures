import AWGNFourteenthAfterThreeGuardFullSupport
import AWGNFourteenthLowTwoFreeOpposedTerminalSevenResidual
import AWGNOneMacroHistoryEnergySevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_low_two_free_rank_seven {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+10)→Fin (r+12)→R)
      (Z : Nat→Fin (r+r+10)→Fin (r+12)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+12))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+10)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+5 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 5≤h → h≤11 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          (∀ (_hh : h=11) (hq : B.q=4) (hb : B.b=3),
            ∃ i : Fin 4,((P.cov (Fin.cast hq.symm i)).pk).weight=0 ∧ ∃ c : Fin 3→R,
              (∀ j,0≤c j) ∧ (∃ a,0<c a) ∧ (∃ a,c a=0) ∧
              ((P.cov (Fin.cast hq.symm i)).pk).val=(fun k=>
                -(AwgnFieldProjection.coordinates (fun j=>v (B.D (Fin.cast hb.symm j))) c k))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_three_guard_full_support hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL proper
  by_cases easy : h≤8 ∧ B.q=2 ∧ B.b=0
  · have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have result := B.two_free_opposed_terminal easy.2.1 easy.2.2 easy.1 P dep hk sp y yL
    let ix : Fin B.q := ⟨0,by have m:=B.multi;omega⟩
    let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
    have αp j : 0≤α j := by dsimp [α];split <;> grind only
    have αm : AwgnFieldProjection.finSum α=1 := by
      unfold α
      rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    obtain ⟨τ,_ts,E⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
      φ hφ0 hφ1 result
    exact ⟨τ,by simpa only [key] using E⟩
  · have hlo : 5≤h := by
      apply Classical.byContradiction
      intro h'
      have q := B.multi
      have c := B.min_count
      exact easy ⟨by omega,by omega,by omega⟩
    exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hlo hi key σ ss B P dep pa h11 pref hit yL proper easy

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
