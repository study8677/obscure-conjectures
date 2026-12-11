import AWGNTwelfthAfterTwoFree
import AWGNTenthOpposedMacrosAnyGuardsSixResidual
import AWGNTenthLowOneGuardSecondTriangleSixResidual
import AWGNTenthLowOneGuardSecondPairSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

def TenthLowFamilyLabelsSixResidual.opposed_two_macros {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {s : Nat→R} {K : R} (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
    ∃ (i j : Fin B.q) (r : R),i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<r ∧
      ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0

set_option maxHeartbeats 10000000 in
theorem twelfth_diagonal_reduce_after_low_one_guard_triangle {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+4 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ {h f : Nat}, (6≤h) → (h≤9) → (f+h-6=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabelsSixResidual (n:=r+4) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=0)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P)) →
        (¬(h≤6 ∧ B.q=2 ∧ B.b=1)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply twelfth_diagonal_reduce_after_two_free hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs h f h5 hi key ω v σ ss B P dep free yl
  let y := fun i j=>v (B.F i) j/ω (B.F i)
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  have liftTerminal (result : OneMacroTerminalSixResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+h-6)) :
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
    let i : Fin B.q := ⟨0,by have m:=B.multi;omega⟩
    let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
    have α0 j : 0≤α j := by dsimp [α];split <;> grind only
    have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    obtain ⟨τ,_,E⟩ := one_macro_terminal_tangent_energySixResidual C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A i) B.F (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
      φ hφ0 hφ1 result
    exact ⟨τ,by simpa only [key] using E⟩
  by_cases op : h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P
  · obtain ⟨small,q2,i,j,c,ij,iz,jz,cp,re⟩ := op
    exact liftTerminal (B.opposed_macros_any_guards_terminal q2 small P i j ij iz jz c cp re hk sp y yl)
  by_cases ev : h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P
  · obtain ⟨small,q2,hb,i,j,d,ij,iz,jz,a,b,ap,bp,re⟩ := ev
    exact liftTerminal (B.one_guard_full_positive_terminal q2 hb small P i j d ij iz jz a b ap bp re hk sp y yl)
  by_cases guard : h≤7 ∧ B.q=2 ∧ B.b=1
  · obtain ⟨small,q2,hb⟩ := guard
    have no : ¬B.one_guard_full_positive P := fun e=>ev ⟨small,q2,e⟩
    rcases B.one_guard_active_routes q2 hb small P dep no hk sp y yl with term|⟨i,j,d,ij,iz,a,ap,re⟩
    · exact liftTerminal term
    · obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij d P iz a ap re hk sp y yl
      rcases H.after_activation_terminal_or_opposed q2 hb small ij sp yl with ⟨⟨term⟩⟩|both
      · obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
          (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
        exact ⟨τ,by simpa only [key] using E⟩
      · by_cases pair : B.k j=1
        · exact liftTerminal (H.second_opposed_pair_terminal q2 hb small ij pair both hk sp yl)
        · have ct := B.height_count
          rw [←B.two_tail_count q2 i j ij,q2] at ct
          have li := B.kpos i
          have lj := B.kpos j
          by_cases tri : B.k j=2
          · exact liftTerminal (H.second_opposed_triangle_terminal q2 hb small ij tri both hk sp yl)
          · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs (by omega) hi key ω v σ ss B P dep free op ev (by intro no;have h:=no.1;omega) yl

  · have h6 : 6≤h := by
      apply Classical.byContradiction
      intro mt
      have bm := B.multi
      have bc := B.min_count
      have H : B.b=0 ∨ B.b=1 := by omega
      rcases H with H|H
      · exact free ⟨by omega,by omega,H⟩
      · exact guard ⟨by omega,by omega,H⟩
    exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs h6 hi key ω v σ ss B P dep free op ev (fun hh=>guard ⟨by have q:=hh.1;omega,hh.2⟩) yl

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
