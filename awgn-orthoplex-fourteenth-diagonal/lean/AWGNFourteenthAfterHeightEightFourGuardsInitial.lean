import AWGNFourteenthAfterHeightEightSingleActivationOnlyTriangle
import AWGNFourteenthHeightEightFourGuardInitialRoutes
import AWGNFourteenthHeightEightFourGuardFirstClassification
import AWGNFourteenthFourGuardProperSupportPartition
import AWGNFourteenthHeightEightActivatedThenOneSpareComplete
import AWGNFourteenthHeightEightOneActivatedOnlyTriangle
import AWGNFourteenthThreeGuardProperSupportPartition
import AWGNFourteenthHeightEightTwoActivatedThenOneSpareComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_height_eight_four_guards_initial {r : Nat} (hr : 5≤r)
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
          (h=8 → B.q=2 → B.b=3 → ∃ (i j : Fin B.q) (d : Fin 1→Fin B.b)
            (l : Fin 2→Fin B.b) (u : Fin 1→R), i≠j ∧ Function.Injective d ∧ Function.Injective l ∧
            (∀ k a,d k≠l a) ∧ (∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0) ∧
            (P.cov i).pk.weight=0 ∧ (∀ k,0<u k) ∧
            (P.cov i).pk.val=(fun p=> -(AwgnFieldProjection.coordinates (fun k=>v (B.D (d k))) u p)) ∧
            ∃ H : LowSomeGuardsInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
              H.HeightEightSingleActivationTrianglePending l) →
          (h=8 → B.q=2 → B.b=4 → ∃ (g : Nat) (i j : Fin B.q) (d : Fin g→Fin B.b)
            (l : Fin (4-g)→Fin B.b) (u : Fin g→R), (g=1 ∨ g=2) ∧ i≠j ∧ Function.Injective d ∧ Function.Injective l ∧
            (∀ k a,d k≠l a) ∧ (∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0) ∧
            (P.cov i).pk.weight=0 ∧ (∀ k,0<u k) ∧
            (P.cov i).pk.val=(fun p=> -(AwgnFieldProjection.coordinates (fun k=>v (B.D (d k))) u p)) ∧
            Nonempty (LowSomeGuardsInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)))) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_height_eight_single_activation_only_triangle hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three
  by_cases sh : h=8 ∧ B.q=2 ∧ B.b=4
  · obtain ⟨hh,hq,hb⟩ := sh
    have fa : f+1=r-2 := by
      have ek : f+h-7=f+1 := congrArg (fun h=>f+h-7) hh |>.trans (by omega)
      exact ek.symm.trans key
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    have one (i : Fin B.q) (e : OneMacroTerminalSevenResidual (centroidBlocks C)
        (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+1)) :=
      one_macro_terminal_tangent_energySevenResidual C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A i) B.F (B.am i) B.fm (fun j k=>Ne.symm (B.fa k i j)) B.fi
        (fun _ j=>if j=0 then 1 else 0)
        (fun _ j=>by split <;> grind only)
        (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 e
    let i₀ : Fin B.q := Fin.cast hq.symm (0:Fin 2)
    rcases B.height_eight_four_guard_initial_routes hq hb hh P hk sp y yL with a|b|many|⟨_,all,a,I,c,lo,ahi,Ii,Iz,cp,cz,bas,ort,_⟩
    · obtain ⟨τ,_ts,e⟩ := one i₀ a
      exact ⟨τ,by simpa only [fa] using e⟩
    · obtain ⟨b⟩ := b
      obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi b φ hφ0 hφ1
      exact ⟨τ,by simpa only [fa] using e⟩
    · obtain ⟨many⟩ := many
      have e := dependent_family_subtarget_energy many.arity (by omega) C full reg ho
        (fun t=>Z (σ (many.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) many.σ many.ss)
        (fun t=>U (σ (many.σ t))) many.A B.F many.ag B.fm many.af many.aa B.fi many.α many.ap many.am φ hφ0 hφ1 many.edges
      exact ⟨many.σ,by simpa only [fa] using e⟩
    · rcases B.height_eight_four_guard_first_classification hq hb hh P hk sp y yL I Ii c cp Iz cz bas ort with
        done|⟨i,j,u,ij,iz,u0,up,anti,oj,oy,od⟩
      · obtain ⟨τ,_ts,e⟩ := one i₀ done
        exact ⟨τ,by simpa only [fa] using e⟩
      · have uz : ∃ k,u k=0 := by
          apply Classical.byContradiction
          intro no
          exact all ⟨i,j,u,ij,iz,fun k=>by have z:=u0 k;have e:u k≠0:=fun h=>no ⟨k,h⟩;grind only,anti⟩
        obtain ⟨g,i,j,d,l,u,gh,ij,di,li,sep,cross,iz,up,rel,⟨H⟩⟩ :=
          B.four_proper_support_to_activated_family hb P hk sp y yL ⟨i,j,u,ij,iz,u0,up,uz,anti,oj,oy,od⟩
        rcases gh with gh|gh|rfl
        · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
            h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three
            (fun _ _ _=>⟨g,i,j,d,l,u,Or.inl gh,ij,di,li,sep,cross,iz,up,rel,⟨H⟩⟩)
        · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
            h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three
            (fun _ _ _=>⟨g,i,j,d,l,u,Or.inr gh,ij,di,li,sep,cross,iz,up,rel,⟨H⟩⟩)
        · have rank : B.k i+B.k j+3=5 := by
            have a := B.two_tail_count hq i j ij
            have b := B.height_count
            omega
          rcases H.height_eight_guards_activated_then_one_spare_complete (l 0) ij (fun k=>sep k 0) (fun k=>cross k 0)
              rank (by decide) iz u up rel hk sp yL with many|two|done
          · obtain ⟨many⟩ := many
            have e := dependent_family_subtarget_energy many.arity (by omega) C full reg ho
              (fun t=>Z (σ (many.σ t)))
              (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) many.σ many.ss)
              (fun t=>U (σ (many.σ t))) many.A B.F many.ag B.fm many.af many.aa B.fi many.α many.ap many.am φ hφ0 hφ1 many.edges
            exact ⟨many.σ,by simpa only [fa] using e⟩
          · obtain ⟨two⟩ := two
            obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
              (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi two φ hφ0 hφ1
            exact ⟨τ,by simpa only [fa] using e⟩
          · obtain ⟨τ,_ts,e⟩ := one i done
            exact ⟨τ,by simpa only [fa] using e⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three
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
