import D21TerminalFreeGeometry
import D21TerminalSelector
import D21AbsorptionLedger

namespace AwgnD21.TerminalSettledPairs
open AwgnCompletion
open AwgnFieldProjection
open AwgnD21.StageState
open AwgnD21.StagePromotion
open AwgnD21.StageProjectionGeometry
open AwgnD21.Activation
open AwgnD21.ReachableRun
open AwgnD21.GuardTransport
open AwgnD21.ControlledHistoryPolar
open AwgnD21.GuardAlignment
open AwgnD21.NumericHistory
open AwgnD21.RealSubsequence
open AwgnD21.Subsequence
open AwgnD21.MovingChart
open AwgnD21.FrameLimits
open AwgnD21.HarmonicTail
open AwgnD21.TerminalFreeGeometry
open AwgnD21.TerminalSelector
open AwgnD21.StagePairLimits
open AwgnD21.TerminalPairLift
open AwgnD21.AbsorptionLedger
open Lean.Grind.OrderedRing

local notation "R" => RatCompletion

/-- Select real terminal raw macro edges of the completed physical
run. The chosen coarse edges are fixed, but no original physical
point-pair or original raw vector is required to converge. -/
theorem settled_raw_edges {n d e axes k : Nat}
    {P : AwgnD21.ProjectionTailData.OriginalFrame R n axes e}
    {W0 : Fin axes → Fin e → R} {N0 : Fin d → Fin e → R}
    {initial : Ledger} (Run : EndRun P W0 N0 k initial)
    (dim : axes+d=e) (wi : CoordinateIndependent W0)
    (un : ∀ j,dot (N0 j) (N0 j)=1)
    (ort : ∀ i j,i≠j→dot (N0 i) (N0 j)=0)
    (wo : ∀ i j,dot (W0 i) (N0 j)=0) :
    ∃ E : List (Fin Run.g×Fin Run.g), k*(k-1)≤2*E.length ∧ E.Pairwise edgeDistinct ∧
      (∀ e∈E,e.1≠e.2) ∧
      ∃ S : R,0≤S ∧
        RealConverges (fun t=>edgeSum
          (groupScore Run.terminal.owner (Run.terminal.weight t) (P.raw (Run.σ t))) E) S := by
  classical
  let A := Run.terminal
  let G := Run.guards
  let K := Run.track
  let X := Run.settled.projection
  let Z (i : Fin Run.g) : Fin e → R :=
    if h : A.live i=true then Classical.choose (Run.settled.bounded i h) else fun _=>0
  have data (i : Fin Run.g) (hi : A.live i=true) :
      (∀ k,Vanishes (fun t=>(X i).localPoint t k-(Z i) k)) ∧
      (∀ a,dot (W0 a) (Z i)=0) ∧
      (∀ a,Vanishes (fun t=>A.mean t i a-chart N0 (Z i) a)) := by
    unfold Z
    rw [dite_eq_left hi]
    exact Classical.choose_spec (Run.settled.bounded i hi)
  let v := fun j=>chart N0 (Z j)
  have ctrl (i : Fin Run.g) (hi : A.live i=true) (j : Fin Run.p) :
      dot (A.basis j) (v i)=0 := by
    have e := data i hi
    apply perpendicular_controlled Run.P' Run.N' W0 N0 dim wi un ort wo A K.C K.wf K.store K.hist
      i (X i) (X i).localPoint (Z i) (fun _=>1)
    · intro j a
      simpa only [Lean.Grind.Semiring.one_mul] using (K.store.packet j).escaping a
    · exact e.1
    · refine ⟨0,fun _ _=>?_⟩
      funext k
      simp only [Lean.Grind.Semiring.one_mul]
    · intro a
      apply AwgnD21.HarmonicMerge.vanishing_congr_tail (e.2.2 a)
      exact ⟨0,fun t _=>by grind⟩
  have polar (i : Fin Run.g) (hi : A.live i=true) (j : Fin Run.r) :
      dot (G.direction j) (v i)≤0 := by
    rw [dot_comm]
    have ne : i≠G.labels j := by
      intro he
      have e := G.not_live j
      rw [←he,hi] at e
      contradiction
    exact actual_guard_polar Run.P' Run.N' W0 N0 dim wi un ort wo A K.C K.wf ne
      (X i) (X (G.labels j)) (K.real j) (fun _=>1) (X i).localPoint (Z i)
      (by simpa only [Lean.Grind.Semiring.one_mul] using (K.real j).escape)
      (data i hi).1 ⟨0,fun _ _=>by funext a; simp only [Lean.Grind.Semiring.one_mul]⟩
  obtain ⟨free,lower⟩ := free_scores A.basis G.direction K.wf.independent G.independent
    G.perpendicular G.nonacute v A.live ctrl polar
  let L := (List.finRange Run.g).filter A.live
  have nodup : L.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have length : L.length=k+(d-(Run.p+Run.r)) := by
    change ((List.finRange Run.g).filter A.live).length=_
    rw [filter_count]
    exact Run.valid.2
  let score := fun e : Fin Run.g×Fin Run.g=>dot (v e.1) (v e.2)
  obtain ⟨E,count,dup,mem,good⟩ := select_terminal_edges L nodup length free score
    (fun i hi j hj _=>lower i j (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2)
  have hpair (a : Fin Run.g×Fin Run.g) (ae : a∈E) :
      RealConverges (fun t=>groupScore A.owner (A.weight t) (P.raw (Run.σ t)) a) (score a) := by
    obtain ⟨mi,mj,ne⟩ := mem a ae
    have hi := (List.mem_filter.mp mi).2
    have hj := (List.mem_filter.mp mj).2
    have g := terminal_group_raw_pair Run.P' Run.N' A K.C K.wf ne (X a.1) (X a.2)
      id (fun t=>Nat.lt_succ_self t) (Z a.1) (Z a.2) (data a.1 hi).1 (data a.2 hj).1
    have eg : score a=dot (Z a.1) (Z a.2) :=
      chart_isometry dim W0 N0 wi un ort wo _ _ (data a.2 hj).2.1
    have fe : (fun t=>groupScore A.owner (A.weight t) (P.raw (Run.σ t)) a) =
        (fun t=>groupScore A.owner (A.weight t) (Run.P'.raw t) a) :=
      congrArg (fun X : Nat → Fin n → Fin e → R=>fun t=>groupScore A.owner (A.weight t) (X t) a)
        Run.raw.symm
    rw [eg,fe]
    exact g
  refine ⟨E,count,dup,fun e he=>(mem e he).2.2,edgeSum score E,good,?_⟩
  exact (real_converges_iff_vanishes _ _).mpr (raw_pair_list_limit E _ score hpair)

end AwgnD21.TerminalSettledPairs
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
