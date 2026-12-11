import AWGNFourteenthAfterThroughHeightFive
import AWGNFourteenthLastDisjointTerminalSevenResidual
import AWGNFourteenthLastFourPositiveTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_through_height_six_rank_seven {r : Nat} (hr : 5≤r)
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
        ∀ (h f : Nat), 7≤h → h≤11 → f+h-7=r-2 →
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
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ 7≤h ∧ 3≤B.k j ∧ B.k j≤4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            (∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
            ∃ (i j : Fin B.q),i≠j ∧ 7≤h ∧ 2≤B.k j ∧
              ∃ H : LowAllGuardsInitialActivationSevenResidual B i j P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_through_height_five hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL proper easy opp single allG case6
  by_cases h6 : h=6
  · classical
    obtain ⟨hq,hb,_pair⟩ := case6 h6
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    have target : f-1=r-2 := by omega
    let ix : Fin B.q := ⟨0,by omega⟩
    let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
    have αp j : 0≤α j := by dsimp [α];split <;> grind only
    have αm : AwgnFieldProjection.finSum α=1 := by
      unfold α
      rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    have lift (x : OneMacroTerminalSevenResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f-1)) :
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
      obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
        φ hφ0 hφ1 x
      exact ⟨τ,by simpa only [target] using e⟩
    have lift' (x : OneMacroTerminalSevenResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+h-7)) :
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) :=
      lift (by simpa only [show f+h-7=f-1 by omega] using x)
    have lift2 (x : Nonempty (TwoMacroSubtargetWitness (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+h-7))) :
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
      obtain ⟨term⟩ := x
      obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
          (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
      exact ⟨τ,by simpa only [key] using e⟩
    have nonFull : ¬B.full_guards_single_macro P := by
      intro H
      obtain ⟨i,j,c,ij,iz,cp,rep⟩ := H
      have z u : (P.cov i).pk.val u+AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0 := by
        have Q := congrFun rep u
        grind only
      obtain ⟨_i,_j,_ij,im,_low,_rest⟩ := allG (by omega) hq (by omega) ⟨i,j,c,ij,iz,cp,z⟩
      omega
    have nonOpp : ¬B.opposed_two_macros P := by
      intro H
      obtain ⟨i,j,c,ij,iz,jz,cp,z⟩ := H
      exact opp (by omega) hq ⟨i,j,c,ij,iz,jz,cp,z⟩
    by_cases four : B.last_four_positive P
    · obtain ⟨i,j,d,e,c,a,b,ij,de,iz,jz,cp,ap,bp,rel,VI⟩ := four
      exact lift (B.last_four_positive_terminal hq hb (by omega) P i j ij d e de iz jz c a b cp ap bp rel VI hk sp y yL)
    · rcases B.last_two_support_routes hq hb P dep nonFull nonOpp four with one|three
      · obtain ⟨i,j,d,e,c,ij,de,iz,cp,re⟩ := one
        obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij d P iz c cp re hk sp y yL
        rcases H.after_activation_with_spare_guard hq hb (by omega) ij e de iz c cp re sp yL with term|dep'
        · exact lift2 term
        · rcases H.secondary_dependency_routes e de sp dep' with tri|boundary
          · exact lift' (H.second_positive_triple_terminal hq hb (by omega) ij e de c cp re tri hk sp yL)
          · obtain ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,br⟩ := H.secondary_boundary_routes e boundary
            rcases br with both|⟨wz,b,bp,anti⟩|⟨jz,b,bp,anti⟩
            · have data : H.secondOpposedMacros := ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,both⟩
              exact lift' (H.secondary_macros_with_spare_terminal hq hb (by omega) ij e de c cp re data hk sp yL)
            · have xMv : coordSize x=1 := by rwa [wz,AwgnFieldToolkit.zero_add] at xM
              obtain ⟨J⟩ := H.old_absorbs_spare e de c cp re κ ks x D b bp anti xMv hk sp yL (wz ▸ wL) xL xG
              rcases J.after_double_activation_terminal_or_opposed hq hb (by omega) ij sp yL with term|two
              · exact lift2 term
              · exact lift' (J.double_activation_opposed_pair_terminal hq hb (by omega) ij two hk sp yL)
            · rcases H.disjoint_activation_terminal hq hb (by omega) e ij de c b cp bp iz jz re anti hk sp yL with term|res
              · exact lift2 term
              · exact lift' res
      · obtain ⟨i,j,d,e,c,a,ij,de,iz,jz,cp,ap,rel⟩ := three
        exact lift' (B.two_macros_one_guard_terminal hq hb (by omega) P i j d e ij de iz jz c a cp ap rel hk sp y yL)
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f (by omega) hi key σ ss B P dep pa h11 pref hit yL proper easy opp single allG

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
