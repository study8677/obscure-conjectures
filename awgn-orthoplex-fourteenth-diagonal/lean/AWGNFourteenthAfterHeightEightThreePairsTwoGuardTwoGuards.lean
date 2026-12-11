import AWGNFourteenthAfterHeightEightFourPairsComplete
import AWGNFourteenthThreePairsTwoGuardFullCircuitTerminal
import AWGNFourteenthShortPureTripleTwoGuardDispatch
import AWGNFourteenthThreePairsOneGuardCircuitDispatch
import AWGNFourteenthTwoPairsTwoGuardCircuitDispatch
import AWGNFourteenthThreeLowPureRoutesSevenResidual
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

def FourteenthLowFamilyLabelsSevenResidual.ThreePairsTwoGuardsAfterTwoGuards {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) : Prop :=
  let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
    Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
  let g : Fin (B.q+(B.b+f))→R :=
    Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
  ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
    1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ AwgnFieldProjection.coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      ¬(a=2 ∧ ∀ i,∃ k,I i=Fin.castAdd (B.b+f) k) ∧
      ¬(∃ hq : B.q=3,∃ g : Fin B.b,a=3 ∧ ∀ i,∃ j,B.threePairsOneGuardIndices hq g j=I i) ∧
      ¬(∃ hb : B.b=2,∃ i j : Fin B.q,i≠j ∧ a=3 ∧ ∀ u,∃ v,B.twoPairsTwoGuardIndices hb i j v=I u)

set_option maxHeartbeats 13000000 in
theorem fourteenth_diagonal_reduce_after_height_eight_three_pairs_two_guard_two_guards {r : Nat} (hr : 5≤r)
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
        ∀ (h f : Nat), 7≤h → h≤10 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ h=8 ∧ B.k j=4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            ¬∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
          ¬(h=B.q+6 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=0) →
          ¬(h=7 ∧ B.q=3 ∧ B.b=1) → ¬(h=7 ∧ B.q=2 ∧ B.b=2) →
          ¬(h=7 ∧ B.q=2 ∧ B.b=3) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=1) →
          ¬(h=8 ∧ B.q=3 ∧ B.b=0) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=2) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=3) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=4) →
          ¬(h=8 ∧ B.q=4 ∧ B.b=0) →
          (h=8 → B.q=3 → B.b=2 →
            B.ThreePairsTwoGuardsAfterTwoGuards P (fun i j=>v (B.F i) j/ω (B.F i))) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  refine fourteenth_diagonal_reduce_after_height_eight_four_pairs_complete hr X T K hT ht hk hu cap φ hφ0 hφ1 ?_
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three h8four h8pairs
  by_cases sh : h=8 ∧ B.q=3 ∧ B.b=2
  · obtain ⟨hh,hq,hb⟩ := sh
    have fa : f+1=r-2 := by
      have ek : f+h-7=f+1 := congrArg (fun h=>f+h-7) hh |>.trans (by omega)
      exact ek.symm.trans key
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    rcases B.height_eight_three_macro_two_guard_initial_routes hq hb hh P sp y yL with W|⟨a,I,c,lo,ahi,Ii,Iz,cp,cz,bas,ort,_⟩
    · obtain ⟨W⟩ := W
      have atLeast : 0<B.q+B.b+f := by omega
      have e := dependent_family_subtarget_energy W.arity atLeast C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · by_cases e4 : a=4
      · subst a
        have one := B.three_pairs_two_guard_full_circuit_terminal hq hb hh (pa (by omega)) P hk sp y yL I c Ii Iz cp cz bas ort
        let i₀ : Fin B.q := Fin.cast hq.symm (0:Fin 3)
        obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
            (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
            (B.A i₀) B.F (B.am i₀) B.fm (fun j k=>Ne.symm (B.fa k i₀ j)) B.fi
            (fun _ j=>if j=0 then 1 else 0) (fun _ j=>by split <;> grind only)
            (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 one
        exact ⟨τ,by simpa only [fa] using e⟩
      · by_cases triple : a=2 ∧ ∀ i,∃ k,I i=Fin.castAdd (B.b+f) k
        · obtain ⟨ea,sel⟩ := triple
          subst a
          have one := B.pure_triple_three_pairs_two_guard_dispatch hb (pa (by omega)) P hk sp y yL I c Ii Iz cp cz sel
          let i₀ : Fin B.q := Fin.cast hq.symm (0:Fin 3)
          obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
              (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
              (B.A i₀) B.F (B.am i₀) B.fm (fun j k=>Ne.symm (B.fa k i₀ j)) B.fi
              (fun _ j=>if j=0 then 1 else 0) (fun _ j=>by split <;> grind only)
              (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 one
          exact ⟨τ,by simpa only [fa] using e⟩
        · by_cases oneGuard : ∃ g : Fin B.b,a=3 ∧ ∀ i,∃ j,B.threePairsOneGuardIndices hq g j=I i
          · obtain ⟨g,ea,sel⟩ := oneGuard
            subst a
            let i₀ : Fin B.q := Fin.cast hq.symm (0:Fin 3)
            let l₀ : Fin B.b := Fin.cast hb.symm (0:Fin 2)
            let l₁ : Fin B.b := Fin.cast hb.symm (1:Fin 2)
            have ne : l₀≠l₁ := fun e=>(by decide : (0:Fin 2)≠1) (Fin.ext (congrArg (fun i : Fin B.b=>i.val) e))
            have spare : ∃ l : Fin B.b,l≠g := by
              by_cases e : l₀=g
              · exact ⟨l₁,fun h=>ne (e.trans h.symm)⟩
              · exact ⟨l₀,e⟩
            obtain ⟨l,lg⟩ := spare
            have ha : B.a=3 := by have e:=B.height_count;omega
            have one := B.three_pairs_one_guard_circuit_dispatch hq ha (pa (by omega)) g l lg P hk sp y yL
              I c Ii Iz cp cz bas ort sel
            obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
                (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
                (B.A i₀) B.F (B.am i₀) B.fm (fun j k=>Ne.symm (B.fa k i₀ j)) B.fi
                (fun _ j=>if j=0 then 1 else 0) (fun _ j=>by split <;> grind only)
                (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 one
            exact ⟨τ,by simpa only [fa] using e⟩
          · have skip : ¬(∃ z : B.q=3,∃ g : Fin B.b,a=3 ∧ ∀ i,∃ j,B.threePairsOneGuardIndices z g j=I i) :=
              fun ⟨_,g,ea,sel⟩=>oneGuard ⟨g,ea,sel⟩
            by_cases twoGuards : ∃ i j : Fin B.q,i≠j ∧ a=3 ∧ ∀ u,∃ v,B.twoPairsTwoGuardIndices hb i j v=I u
            · obtain ⟨i,j,ij,ea,sel⟩ := twoGuards
              subst a
              obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ij
              rcases B.two_pairs_two_guard_circuit_dispatch hb (pa (by omega)) i j k ij (Ne.symm ki) (Ne.symm kj)
                P hk sp y yL I c Ii Iz cp cz bas ort sel with two|one
              · obtain ⟨two⟩ := two
                obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
                  (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi two φ hφ0 hφ1
                exact ⟨τ,by simpa only [fa] using e⟩
              · obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
                    (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
                    (B.A i) B.F (B.am i) B.fm (fun j k=>Ne.symm (B.fa k i j)) B.fi
                    (fun _ j=>if j=0 then 1 else 0) (fun _ j=>by split <;> grind only)
                    (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 one
                exact ⟨τ,by simpa only [fa] using e⟩
            · have skip₂ : ¬(∃ z : B.b=2,∃ i j : Fin B.q,i≠j ∧ a=3 ∧ ∀ u,∃ v,B.twoPairsTwoGuardIndices z i j v=I u) :=
                fun ⟨_,i,j,ij,ea,sel⟩=>twoGuards ⟨i,j,ij,ea,sel⟩
              have rem : B.ThreePairsTwoGuardsAfterTwoGuards P y := ⟨a,I,c,lo,by omega,Ii,Iz,cp,cz,bas,ort,triple,skip,skip₂⟩
              exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
                h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three h8four h8pairs
                (fun _ _ _=>rem)
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three h8four h8pairs
      (fun hh hq hb=>(sh ⟨hh,hq,hb⟩).elim)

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
