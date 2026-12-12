import AWGNFourteenthAlignedHistoriesWithCoverLineCompleteExact
import AWGNHistoryGuardOppositionWithRetainedHistoryFullSpanExactClock
import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNAlignedTwoHistoriesOneGuardLine
import AWGNHistoryGuardOppositionWithRetainedHistoryFullSpan
import AWGNFourteenthRankThreeTwoCoversOneGuardThenTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_disjoint_cover_guard_with_retained_cover_line_exact
    {m n f h a e : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (k c : Fin B.q) (kc : k≠c) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+(B.k k+1))+B.k c=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (kA : ∀ u a,B.A k u≠A a)
    (dA : ∀ a,B.D d≠A a) (cA : ∀ a b,B.A c a≠A b)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (kt : ∀ a b,dot (E a) (v (B.A k b))=0)
    (eqd : ∀ a,dot (E a) (v (B.D d))=0)
    (ec : ∀ a,dot (E a) (P.cov c).pk.val=0)
    (et : ∀ a (u : Fin (B.k c)),dot (E a) (v (B.A c u.succ))=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0)
    (oldCross : ∀ (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k d) (B.activatesOneProbes k d)),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (χ t)=R'.σ (δ t))→∀ a,dot (E a) Y.val=0)
    (endCross : ∀ (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.activatesOneSites k d) (B.A c) (fun i : Fin 0=>Fin.elim0 i))
        (joinVectors (Fin.cases (P.cov c).pk.val (joinVectors (B.activatesOneProbes k d)
          (fun i : Fin (B.k c)=>v (B.A c i.succ)))) (fun i : Fin 0=>v (Fin.elim0 i)))),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (χ t)=R'.σ (δ t))→∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let M := B.activatesOneSites k d
  let D := B.activatesOneProbes k d
  let Ps := P.rebase L.σ L.ss
  have sp' t : 0<s (L.σ t) := sp _
  have yl' a b : RealConverges (fun t=>Z (L.σ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) L.σ L.ss
  obtain ⟨RH⟩ := B.low_one_guard_initial_activation k c kc d Ps kz r rp cd K0 sp' y yl'
  let U := RH.stage
  let La := L.alongSixResidual U.σ U.ss
  let Ra := U.unbaseSixResidual (fr:=P.frame) L.σ L.ss
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    mem inj RH.mem RH.inj sp ω v P.iw P.iv
  have ED a b : dot (E a) (D b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
    (fun b=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using kt a b.succ)
    (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using eqd a) b
  have ap U (uk : ∀ a,U≠B.A k a) (ud : U≠B.D d) b : U≠M b :=
    Fin.addCases (motive:=fun b=>U≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ud) b
  have ma b a : M b≠A a := Fin.addCases (motive:=fun b=>M b≠A a)
    (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using kA b a)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using dA a) b
  have xD := B.mixed_pair_historical_cross P k d kz r rp cd La δ ds X' kA dA sp
  let κ := fun t=>U.σ (δ t)
  have ks := strict_steps_compose_sequences U.σ δ U.ss ds
  have yE := oldCross Ra' δ ds Y κ ks (fun _=>rfl)
  have cM a b : B.A c a≠M b := ap _ (B.dis c k (Ne.symm kc) a) (Ne.symm (B.da d c a)) b
  exact B.aligned_histories_with_cover_line_complete_exact c P K0 sp y yl rank La Ra time δ ds X' Y
    mem inj RH.mem RH.inj ma fd RH.fdis cA cM EI EW ey RH.pInd RH.pW RH.pY ED ec RH.pJ et
    (fun a u=>RH.pTail a u.succ) xD yE (by
      intro Stage η es XX _ _ _
      let M' := entryJoin3 A (B.A c) (fun i : Fin 0=>Fin.elim0 i)
      have sep U (ua : ∀ a,U≠A a) (uc : ∀ a,U≠B.A c a) b : U≠M' b :=
        Fin.addCases (motive:=fun b=>U≠M' b)
          (fun b=>Fin.addCases (motive:=fun b=>U≠M' (Fin.castAdd 0 b))
            (fun b=>by simpa only [M',entryJoin3_left] using ua b)
            (fun b=>by simpa only [M',entryJoin3_middle] using uc b) b)
          (fun b=>Fin.elim0 b) b
      exact B.mixed_pair_historical_cross P k d kz r rp cd Stage η es XX
        (fun a=>sep _ (kA a) (B.dis k c kc a)) (sep _ dA (B.da d c)) sp)
    (fun Stage η es XX ζ zs clk=>endCross Stage η es XX (fun t=>κ (ζ t))
      (strict_steps_compose_sequences κ ζ ks zs) clk)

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
