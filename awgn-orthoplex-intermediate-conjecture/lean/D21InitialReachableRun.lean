import D21ReachableRun
import D21InitialSourceStage

namespace AwgnD21.InitialReachableRun
open AwgnCompletion
open AwgnFieldProjection
open AwgnD21.StageState
open AwgnD21.StagePromotion
open AwgnD21.Activation
open AwgnD21.InitialSourceStage
open AwgnD21.StageControlRates
open AwgnD21.StageProjectionGeometry
open AwgnD21.ProjectionTailData
open AwgnD21.GuardTransport
open AwgnD21.HistoryStore
open AwgnD21.ControlledHistoryPolar
open AwgnD21.ReachableRun
open AwgnD21.FrameLimits
open AwgnD21.RealSubsequence

local notation "R" => RatCompletion

/-- The actual physical starting state has one unit mass per original
singular group, no historical packets, no pivots, and no guards. -/
theorem run_from_source {n r e d k : Nat} (P : OriginalFrame R n r (e+1))
    (N : Nat → Fin d → Fin (e+1) → R) (W0 : Fin r → Fin (e+1) → R)
    (N0 : Fin d → Fin (e+1) → R)
    (dim : r+d=e+1) (wi : CoordinateIndependent W0) (count : n=k+d)
    (law : SourceLaws P N W0 N0)
    (un : ∀ j,dot (N0 j) (N0 j)=1)
    (o0 : ∀ i j,i≠j→dot (N0 i) (N0 j)=0)
    (wo : ∀ i j,dot (W0 i) (N0 j)=0)
    (moving : ∃ T,∀ t,T≤t→(∀ j,dot (N t j) (N t j)=1) ∧
      (∀ i j,i≠j→dot (N t i) (N t j)=0) ∧
      ∀ i j,dot (P.axes t i) (N t j)=0) :
    Nonempty (EndRun P W0 N0 k (ledger (baseStage P N) (baseGuardians P N))) := by
  classical
  let A := baseStage P N
  let G := baseGuardians P N
  obtain ⟨T,hT⟩ := law.table
  obtain ⟨M,hM⟩ := moving
  have diag : ∃ T,∀ t,T≤t→∀ i,P.deficit t i i=0 := ⟨T,fun t ht=>(hT t ht).1⟩
  have bn : ∃ T,∀ t,T≤t→∀ i,AwgnD21.ActualNorm.norm (P.raw t i)≤P.profile t i :=
    ⟨T,fun t ht=>(hT t ht).2⟩
  have rt : Rates A 1 := base_rates P N ⟨M,fun t ht=>⟨(hM t ht).1,(hM t ht).2.1⟩⟩ bn
  have wf : WellFormed A 0 := base_wellformed P N diag
  have link : Context P N A := ⟨fun _ _=>rfl,rfl,rfl,M,fun t ht=>(hM t ht).2.2⟩
  let S := baseHistory P N
  have past : ChartedStore P W0 N0 A S := ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  let tr : Tracked P N W0 N0 A G := ⟨0,by grind,wf,link,1,rt,S,past,fun i=>Fin.elim0 i⟩
  let C (i : Fin r) (j : Fin (e+1)) := if 0≤W0 i j then W0 i j+1 else -W0 i j+1
  have c0 (i : Fin r) (j : Fin (e+1)) : 0≤C i j := by dsimp [C]; split <;> grind
  have bound (i : Fin r) (j : Fin (e+1)) :
      EventuallyBounded (fun t=>P.axes t i j) (C i j) := by
    have one : (0:R)<1 := by grind
    obtain ⟨N,hN⟩ := law.axisLimit i j 1 one
    refine ⟨N,fun t ht=>?_⟩
    have e := (hN t ht).1
    have b := (hN t ht).2
    change -C i j≤P.axes t i j ∧ P.axes t i j≤C i j
    unfold C
    split <;> constructor <;> grind
  exact actual_reachable_run tr (base_valid P N count) law dim wi un o0 wo C c0 bound

end AwgnD21.InitialReachableRun
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local assumption: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected dependency {ax} in {name}"
      n := n + 1
  logInfo m!"audited {n} local declarations"
