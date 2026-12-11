import AWGNWeightedTwelfthFourPairWitnessShape
import AWGNTwelfthRankFourOneGuardTerminal
import AWGNTwelfthPureFourPairsTerminal
import AWGNTwelfthPureRankFourThreeBlocksTerminal
import AWGNTwelfthActualFourPairPhysical
import AWGNTwelfthLowOneGuardSecondTetrahedron
import AWGNTwelfthAfterRankOneAllSingular
import AWGNTwelfthAfterLowOneGuardTriangle
import AWGNWeightedTwelfthMultiWitness
import AWGNTenthThreeLowPureRoutesSixResidual
import AWGNTenthLowThreeSecondRetuneSixResidual
import AWGNTenthLowTriplePositiveTerminalSixResidual
import AWGNTwelfthAfterFullRankOneGuard
import AWGNTenthWeightedLowMultiIndependentSixResidual
import AWGNTenthLowTwoFreeOpposedTerminalSixResidual
import AWGNOneMacroHistoryEnergySixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
theorem twelfth_diagonal_reduce_after_six_pure_line_and_one_guard_shape {r : Nat} (hr : 5≤r)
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
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P → TwelfthResidualShape h B.q B.b →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=0)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.opposed_two_macros P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P)) →
        (¬(h≤7 ∧ B.q=2 ∧ B.b=1)) →
        (¬(h=6 ∧ B.q=3)) →
        (¬(h=9 ∧ B.q=4 ∧ B.b=1)) →
        (¬(h=7 ∧ B.q=3 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=4 ∧ B.b=0)) →
        (¬(h=8 ∧ B.q=3 ∧ B.b=1)) →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply twelfth_diagonal_reduce_after_rank_one_all_singular hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,h9,smin,n1,line⟩ := res
  have LH := fo.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at LH
  have lenS := CC.anchor_count.2
  have minS := AwgnFieldProjection.count_sites_constant_lower CC.singularBlocks
    (AwgnFieldProjection.singular_block_at_least_two CC)
  have split := CC.split_cardinalities.2
  have h4 : 4≤H.length := by omega
  have M := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at M
  have vc := C.kept_summary.1
  have keep : countSites C.keptBlocks=r+4 := by omega
  have key : F.length+H.length-6=r-2 := by omega
  have lb := weighted_twelfth_multisimplex_with_four_pair_witness_shape C full reg ho keep Z hZ U hU Up K hk Ucap
    w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr
    smin (by
      have empty (b : countSites CC.regularBlocks=0) : CC.regularBlocks=[] :=
        AwgnFieldProjection.regular_empty_of_zero_sites CC.regularBlocks
          (fun D dm=>(Cnn D (CC.whole_reorder.symm.subset (List.mem_append_left _ dm))).nonempty) b
      exact ⟨(fun h=>h9 ⟨h.1,empty h.2⟩),n1,(fun h=>line ⟨empty h.1,h.2⟩)⟩)
    (fun σ ss B P pairsOf dep shape=>by
      let y := fun i j=>v (B.F i) j/ω (B.F i)
      have yl i j : RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (y i j) :=
        limit_along_strict_steps _ _ (fin _ (B.fm i) (B.fp i) j) σ ss
      by_cases four : H.length=9 ∧ B.q=4 ∧ B.b=1
      · have UT : DivergesPositively (fun t=>U (σ t)) := by
          intro a
          obtain ⟨N,H⟩ := hU a
          exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
        obtain ⟨τ,_,E⟩ := B.four_pair_one_guard_energy C full reg ho keep (fun t=>Z (σ t))
          (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) UT (fun t=>Up (σ t))
          K hk (fun t=>Ucap (σ t)) (fun t=>w (σ t)) ω v (fun t=>w0 (σ t))
          (fun D dm=>limit_along_strict_steps _ _ (wl D dm) σ ss)
          (fun D dm j=>limit_along_strict_steps _ _ (vl D dm j) σ ss) mass
          (fun D dm p j=>limit_along_strict_steps _ _ (fin D dm p j) σ ss)
          four.2.1 four.2.2 (pairsOf.2.1 (Or.inl ⟨four.1,four.2.2⟩) four.2.1) φ hφ0 hφ1
        have eq : 3+F.length=F.length+H.length-6 := by have Q:=four.1;omega
        exact ⟨τ,by simpa only [eq] using E⟩
      · by_cases seven : H.length=7 ∧ B.q=3 ∧ B.b=0
        · have HH := B.height_count
          have b4 : B.a=4 := by obtain ⟨x,y,z⟩:=seven;omega
          have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
          rcases B.pure_rank_four_three_blocks_terminal b4 seven.2.1 seven.2.2
            (pairsOf.2.2 (Or.inl ⟨seven.1,seven.2.2⟩) seven.2.1) P dep hk sp y yl with term|term
          · obtain ⟨term⟩ := term
            obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
              (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
            have eq : F.length+1=F.length+H.length-6 := by have Q:=seven.1;omega
            exact ⟨τ,by simpa only [eq] using E⟩
          · let i : Fin B.q := ⟨0,by have m:=B.multi;omega⟩
            let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
            have α0 j : 0≤α j := by dsimp [α];split <;> grind only
            have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
            obtain ⟨τ,_,E⟩ := one_macro_terminal_tangent_energySixResidual C full reg ho
              (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
              (B.A i) B.F (B.am i) B.fm (fun a j=>Ne.symm (B.fa j _ a)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
              φ hφ0 hφ1 term
            have eq : F.length+1=F.length+H.length-6 := by have Q:=seven.1;omega
            exact ⟨τ,by simpa only [eq] using E⟩
        · by_cases eight : H.length=8 ∧ B.q=4 ∧ B.b=0
          · have HH := B.height_count
            have b4 : B.a=4 := by obtain ⟨x,y,z⟩:=eight;omega
            have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
            have eq : F.length+2=F.length+H.length-6 := by have Q:=eight.1;omega
            rcases B.pure_four_pairs_terminal b4 eight.2.1 eight.2.2
              (pairsOf.2.1 (Or.inr ⟨eight.1,eight.2.2⟩) eight.2.1) P dep hk sp y yl with term|term|term
            · obtain ⟨term⟩ := term
              obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
                (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
              exact ⟨τ,by simpa only [eq] using E⟩
            · obtain ⟨term⟩ := term
              have E := term.energy C full reg ho (fun t=>Z (σ t))
                (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi φ hφ0 hφ1
              exact ⟨term.σ,by simpa only [eq] using E⟩
            · obtain ⟨term⟩ := term
              have E := term.energy C full reg ho (fun t=>Z (σ t))
                (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi (by omega) φ hφ0 hφ1
              exact ⟨term.σ,by simpa only [Nat.add_comm 2 F.length,eq] using E⟩
          · by_cases guarded : H.length=8 ∧ B.q=3 ∧ B.b=1
            · have HH := B.height_count
              have b4 : B.a=4 := by obtain ⟨x,y,z⟩:=guarded;omega
              have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
              have eq : F.length+2=F.length+H.length-6 := by have Q:=guarded.1;omega
              rcases B.rank_four_one_guard_terminal b4 guarded.2.1 guarded.2.2
                (pairsOf.2.2 (Or.inr ⟨guarded.1,guarded.2.2⟩) guarded.2.1) P dep hk sp y yl with term|term|term
              · obtain ⟨term⟩ := term
                obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
                  (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
                exact ⟨τ,by simpa only [eq] using E⟩
              · obtain ⟨term⟩ := term
                have E := term.energy C full reg ho (fun t=>Z (σ t))
                  (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi φ hφ0 hφ1
                exact ⟨term.σ,by simpa only [eq] using E⟩
              · obtain ⟨term⟩ := term
                have E := term.energy C full reg ho (fun t=>Z (σ t))
                  (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi (by omega) φ hφ0 hφ1
                exact ⟨term.σ,by simpa only [Nat.add_comm 2 F.length,eq] using E⟩
            · by_cases easy : H.length≤7 ∧ B.q=2 ∧ B.b=0
              · have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
                have result := B.two_free_opposed_terminal easy.2.1 easy.2.2 easy.1 P dep hk sp y yl
                let ix : Fin B.q := ⟨0,by have m:=B.multi;omega⟩
                let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
                have αp j : 0≤α j := by dsimp [α];split <;> grind only
                have αm : finSum α=1 := by
                  unfold α
                  rw [AwgnFieldProjection.finSum_single (fun _=>1)]
                obtain ⟨τ,_ts,E⟩ := one_macro_terminal_tangent_energySixResidual C full reg ho
                  (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
                  (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
                  φ hφ0 hφ1 result
                exact ⟨τ,E⟩
              · rw [key]
                have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
                have liftTerminal (result : OneMacroTerminalSixResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (F.length+H.length-6)) :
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
                by_cases pure : H.length=6 ∧ B.q=3
                · have pa := pairsOf.1 (by omega) pure.2
                  rcases B.three_low_pure_routes pure.2 pa (by omega) P dep hk sp y yl with term|⟨i,j,k,ij,ki,kj,stage,step⟩|three
                  · obtain ⟨term⟩ := term
                    obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
                      (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
                    have ke : F.length=r-2 := by have eq:=pure.1;omega
                    exact ⟨τ,by simpa only [ke] using E⟩
                  · have E := stage.second_divergent_terminal pure.2 pa k ki kj step hk sp yl
                    exact liftTerminal (by simpa only [show F.length+H.length-6=F.length by have e:=pure.1;omega] using E)
                  · obtain ⟨I,c,Ii,Iz,cp,cz⟩ := three
                    have E := B.triple_positive_terminal pure.2 pa P I Ii Iz c cp cz hk sp y yl
                    exact liftTerminal (by simpa only [show F.length+H.length-6=F.length by have e:=pure.1;omega] using E)
                by_cases op : H.length≤7 ∧ B.q=2 ∧ B.opposed_two_macros P
                · obtain ⟨small,q2,i,j,c,ij,iz,jz,cp,re⟩ := op
                  exact liftTerminal (B.opposed_macros_any_guards_terminal q2 small P i j ij iz jz c cp re hk sp y yl)
                by_cases ev : H.length≤7 ∧ B.q=2 ∧ B.one_guard_full_positive P
                · obtain ⟨small,q2,hb,i,j,d,ij,iz,jz,a,b,ap,bp,re⟩ := ev
                  exact liftTerminal (B.one_guard_full_positive_terminal q2 hb small P i j d ij iz jz a b ap bp re hk sp y yl)
                by_cases guard : H.length≤7 ∧ B.q=2 ∧ B.b=1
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
                        · have tet : B.k j=3 := by omega
                          exact liftTerminal (H.second_opposed_tetrahedron_terminal q2 hb small ij tet both hk sp yl)
      
                · have h6 : 6≤H.length := by
                    apply Classical.byContradiction
                    intro mt
                    have bm := B.multi
                    have bc := B.min_count
                    have H : B.b=0 ∨ B.b=1 := by omega
                    rcases H with H|H
                    · exact easy ⟨by omega,by omega,H⟩
                    · exact guard ⟨by omega,by omega,H⟩
                  exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs h6 hi key ω v σ ss B P dep shape easy op ev guard pure four seven eight guarded yl)
  simpa only [key] using lb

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
