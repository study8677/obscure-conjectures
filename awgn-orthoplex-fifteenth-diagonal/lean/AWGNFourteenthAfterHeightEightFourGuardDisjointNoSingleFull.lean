import AWGNFourteenthAfterHeightEightFourGuardDisjointOnly
import AWGNFourteenthRetainedOneDisjointTwoSparesExcludeSingleFull
import AWGNFourteenthHeightEightFourGuardRepeatedComplete
import AWGNFourteenthRetainedOneDisjointTwoSparesExcludePure
import AWGNFourteenthRepeatedOneAfterFamilyScheduled
import AWGNFourteenthHeightEightFourGuardTwoActivatedSingleOnly
import AWGNFourteenthHeightEightFourGuardOneActivatedSingleNarrow
import AWGNFourteenthHeightEightFourGuardOneActivatedReduction
import AWGNFourteenthHeightEightFourGuardOneActivatedBoth
import AWGNFourteenthHeightEightFourGuardTwoActivatedComplete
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
theorem fourteenth_diagonal_reduce_after_height_eight_four_guard_disjoint_no_single_full {r : Nat} (hr : 5≤r)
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
          (h=8 → B.q=2 → B.b=4 → ∃ (i j : Fin B.q) (d : Fin 1→Fin B.b)
            (l : Fin 3→Fin B.b) (u : Fin 1→R), i≠j ∧ Function.Injective d ∧ Function.Injective l ∧
            (∀ k a,d k≠l a) ∧ (∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0) ∧
            (P.cov i).pk.weight=0 ∧ (∀ k,0<u k) ∧
            (P.cov i).pk.val=(fun p=> -(AwgnFieldProjection.coordinates (fun k=>v (B.D (d k))) u p)) ∧
            ∃ (H : LowSomeGuardsInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)))
              (τ : Nat→Nat) (_ : StrictSteps τ)
              (_O' : HistoricalCompactOn H.stage P.W0 ω v τ),
              let y := fun i j=>v (B.F i) j/ω (B.F i)
              let p := (P.cov j).pk
              ∃ (d₂ : Fin 1→Fin B.b) (l₂ : Fin 2→Fin B.b) (u₂ : Fin 1→R),
                Function.Injective d₂ ∧ Function.Injective l₂ ∧
                (∀ k a,d₂ k≠l₂ a) ∧ (∀ k a,d k≠d₂ a) ∧ (∀ k a,d k≠l₂ a) ∧
                (∀ k a,dot (v (B.D (d k))) (v (B.D (d₂ a)))=0) ∧
                (∀ k a,dot (v (B.D (d k))) (v (B.D (l₂ a)))=0) ∧
                (∀ k a,dot (v (B.D (d₂ k))) (v (B.D (l₂ a)))=0) ∧
                (∀ k,0<u₂ k) ∧ (∀ k f,dot (v (B.D (d₂ k))) (y f)=0) ∧
                  (p.weight=0 ∧ p.val=(fun j=> -(AwgnFieldProjection.coordinates (fun k=>v (B.D (d₂ k))) u₂ j)) ∧
                    FourteenthLowFamilyLabelsSevenResidual.RetainedOneDisjointTwoSparesNoSingleFullResidual (B:=B) (i:=i) (j:=j) (d:=d) (P:=P) (y:=y) d₂ l₂)) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_height_eight_four_guard_disjoint_only hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three first
  by_cases sh : h=8 ∧ B.q=2 ∧ B.b=4
  · obtain ⟨hh,hq,hb⟩ := sh
    have fa : f+1=r-2 := by
      have ek : f+h-7=f+1 := congrArg (fun h=>f+h-7) hh |>.trans (by omega)
      exact ek.symm.trans key
    obtain ⟨i,j,d,l,u,ij,di,li,sep,cross,iz,up,rel,H,τ,ts,O',d₂,l₂,u₂,d₂i,l₂i,s₂,dd₂,dl₂,ddO,dlO,glO,up₂,oy₂,pz,opp₂,_res⟩ := first hh hq hb
    have rank : B.k i+B.k j=2 := by
      have a := B.two_tail_count hq i j ij
      have b := B.height_count
      omega
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    have one (w : OneMacroTerminalSevenResidual (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (f+1)) :=
      one_macro_terminal_tangent_energySevenResidual C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A i) B.F (B.am i) B.fm (fun j k=>Ne.symm (B.fa k i j)) B.fi
        (fun _ j=>if j=0 then 1 else 0) (fun _ j=>by split <;> grind only)
        (fun _=>AwgnFieldProjection.finSum_single (fun _=> (1:R)) 0) φ hφ0 hφ1 w
    have guardA k : dot (v (B.D (d₂ k))) (P.cov i).pk.val=0 := by
      have A : (P.cov i).pk.val=(fun a=>(-u 0)*v (B.D (d 0)) a) := by
        funext a
        have he := congrFun rel a
        simpa only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
          show ∀ x y : R,-(x*y)=(-x)*y by intro x y;grind only] using he
      rw [A,dot_scale_right_real,AwgnFieldProjection.dot_comm (v (B.D (d₂ k))),ddO 0 k,AwgnFieldToolkit.mul_zero]
    rcases H.height_eight_retained_one_disjoint_two_spares_exclude_single_full d₂ d₂i ij dd₂ ddO rank iz pz u up rel u₂ up₂ opp₂
      guardA oy₂ l₂ l₂i dl₂ s₂ dlO glO hk sp yL with many|two|done|res
    · obtain ⟨many⟩ := many
      have e := dependent_family_subtarget_energy many.arity (Nat.lt_of_lt_of_le (by decide : 0<4) (Nat.le_add_right 4 f)) C full reg ho
        (fun t=>Z (σ (many.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) many.σ many.ss)
        (fun t=>U (σ (many.σ t))) many.A B.F many.ag B.fm many.af many.aa B.fi many.α many.ap many.am φ hφ0 hφ1 many.edges
      exact ⟨many.σ,by simpa only [fa] using e⟩
    · obtain ⟨two⟩ := two
      obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi two φ hφ0 hφ1
      exact ⟨τ,by simpa only [fa] using e⟩
    · obtain ⟨τ,_ts,e⟩ := one done
      exact ⟨τ,by simpa only [fa] using e⟩
    · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
        h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three
        (fun _ _ _=>⟨i,j,d,l,u,ij,di,li,sep,cross,iz,up,rel,H,τ,ts,O',d₂,l₂,u₂,d₂i,l₂i,s₂,dd₂,dl₂,ddO,dlO,glO,up₂,oy₂,pz,opp₂,res⟩)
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
