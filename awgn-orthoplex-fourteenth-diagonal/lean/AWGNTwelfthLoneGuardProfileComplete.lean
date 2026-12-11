import AWGNTwelfthLoneGuardOnlyOpposedPending
import AWGNTwelfthOpposedLoneGuardUntilPairs
import AWGNTwelfthOpposedHeadWithLoneGuardCloses
import AWGNTwelfthOpposedHeadAndRetainedCloses
import AWGNTwelfthOpposedRetainedWithLoneGuardCloses
import AWGNTwelfthRankThreeOpposedActualEntry
import AWGNTwelfthLoneGuardWitnessEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19500000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_lone_guard_profile_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    (hh : h=7) (hq : B.q=3) (hb : B.b=1) (cnt : base.length=7+f)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) := by
  classical
  have hc := B.height_count
  have ha : B.a=3 := by omega
  rcases B.rank_three_lone_guard_only_initial_opposed_pending ha hq hb cnt P dep K0 sp y yl with one|two|three|old
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr three)
  obtain ⟨i,j,r,ij,iz,jz,rp,opp⟩ := old
  have anti : (P.cov i).pk.val=(fun a=> -(r*(P.cov j).pk.val a)) := funext (fun a=>by have e:=opp a;grind only)
  have third : ∀ i j : Fin 3,i≠j→∃ k,k≠i ∧ k≠j := by decide
  obtain ⟨k',ki',kj'⟩ := third (Fin.cast hq i) (Fin.cast hq j)
    (fun e=>ij (Fin.ext (congrArg (fun w : Fin 3=>w.val) e)))
  let k := Fin.cast hq.symm k'
  have ki : k≠i := fun e=>ki' (Fin.ext (congrArg (fun w : Fin B.q=>w.val) e))
  have kj : k≠j := fun e=>kj' (Fin.ext (congrArg (fun w : Fin B.q=>w.val) e))
  have cnt' : base.length=6+B.b+f := by rw [cnt,hb]
  have rank := B.rank_three_count_from_six_and_guards cnt' i j k ij (Ne.symm ki) (Ne.symm kj)
  let d : Fin B.b := ⟨0,by omega⟩
  obtain ⟨H,oldG,qd,⟨R0⟩⟩ := B.rank_three_opposed_pair_prepared_entry P i j k ij ki kj iz jz r rp anti K0 sp y yl
  rcases R0.opposed_lone_guard_until_pairs ki kj rank d qd K0 sp yl with sized|term|branches
  · exact Or.inr (Or.inr sized)
  · exact Or.inl term
  let p := (P.cov k).pk
  let V := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d)) (Fin.cases R0.x (fun _ : Fin 1=>p.val))
  have V0 : V 0=R0.x := rfl
  have V1 : V 1=p.val := rfl
  have V2 : V 2=v (B.D d) := rfl
  rcases branches with ⟨hz,kz,cancel,other,yorth⟩|⟨hz,_dz,cancel,other,yorth⟩|⟨kz,_dz,cancel,other,yorth⟩
  · have e : PositivePairCancellation (V 0) (V 1) := cancel
    rw [V0,V1] at e
    obtain ⟨c,cp,ce⟩ := positive_pair_ratio e
    have gd : dot (V 1) (V 2)=0 := (other 2 (by decide) (by decide)).2
    have qy u : dot (V 1) (y u)=0 := (yorth u).2
    exact Or.inl (R0.opposed_head_and_retained_close ki kj rank d (qd d)
      (by simpa only [V1,V2] using gd) (fun u=>by simpa only [V1] using qy u) hz kz c cp ce K0 sp yl)
  · have e : PositivePairCancellation (V 0) (V 2) := cancel
    rw [V0,V2] at e
    have dk : dot (V 2) (V 1)=0 := (other 1 (by decide) (by decide)).2
    have dy u : dot (V 2) (y u)=0 := (yorth u).2
    rcases R0.opposed_head_absorbs_lone_guard_closes oldG ki kj rank d (qd d) hz e
      (by simpa only [V1,V2] using dk) (fun u=>by simpa only [V2] using dy u) K0 sp yl with win|win
    · exact Or.inr (Or.inl win)
    · exact Or.inl win
  · have e : PositivePairCancellation (V 1) (V 2) := cancel
    rw [V1,V2] at e
    have dx : dot (V 2) (V 0)=0 := (other 0 (by decide) (by decide)).2
    have dy u : dot (V 2) (y u)=0 := (yorth u).2
    rcases R0.opposed_retained_absorbs_lone_guard_closes oldG ki kj rank d (qd d) iz jz r rp anti kz e
      (by simpa only [V0,V2] using dx) (fun u=>by simpa only [V2] using dy u) K0 sp yl with win|win
    · exact Or.inr (Or.inl win)
    · exact Or.inl win

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
