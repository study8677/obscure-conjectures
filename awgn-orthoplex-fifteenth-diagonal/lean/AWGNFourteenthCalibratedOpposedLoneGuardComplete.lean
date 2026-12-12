import AWGNFourteenthCalibratedOpposedLoneGuardGeometry
import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNPreparedHeadOrRetainedLastActivation
import AWGNStableGroupsAfterOpposedAndGuardSponsorSix
import AWGNOnePreparedHeadLastGuardDichotomy
import AWGNThreeSimplexesSecondSingletonOnHeadClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 33000000 in
theorem FirstMixedGuardFamilyPacketSeven.calibrated_retained_pair_without_guard_closes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j₀ d P y} {I₀ : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I₀) (j k : Fin B.q) (ik : i≠k) (jk : j≠k)
    (rank : B.k i+1+B.k k=3)
    (qk : dot (P.cov j).pk.val (P.cov k).pk.val=0) (qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (ij : i≠j) (pair : B.k j=1)
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0)
    (K0 : 0≤K)
    (wz : R0.Ω=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*(P.cov j).pk.val a=0)
    (sp : ∀ t,0<s t) (yl : ∀ a j,RealConverges (fun t=>Z t (B.F a) j) (y a j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  let good := fun D=>D∈base
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) (B.activatesOneSites i d) (B.A j)
  let c1 := (⟨0,B.kpos j⟩ : Fin (B.k j)).succ
  let E := joinVectors (B.activatesOneProbes i d) (Fin.cases (P.cov j).pk.val
    (fun _ : Fin 1=>v (B.A j c1)))
  obtain ⟨J⟩ := B.low_one_guard_initial_activation i j ij d P iz r₀ rp₀ op₀ K0 sp y yl
  obtain ⟨L⟩ := B.low_one_guard_initial_activation i k ik d P iz r₀ rp₀ op₀ K0 sp y yl
  have dj : dot (v (B.D d)) (P.cov j).pk.val=0 := by
    simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
      J.pJ (Fin.natAdd (B.k i) (0:Fin 1))
  have dk : dot (v (B.D d)) (P.cov k).pk.val=0 := by
    simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
      L.pJ (Fin.natAdd (B.k i) (0:Fin 1))
  obtain ⟨mg,mi,eInd,eW,_shift,act,_whenAct⟩ := R0.calibrated_opposed_retained_pair j (Ne.symm ij) pair dj wz jz r rp op K0 sp yl
  obtain ⟨QI,QW,QP,QY⟩ := R0.calibrated_pair_lone_guard_geometry j k ik jk dk qk qy yl eInd eW
  let p := (P.cov k).pk
  have Asep X (xi : ∀ a,X≠B.A i a) (xd : X≠B.D d) a : X≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>X≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using xi a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using xd) a
  have Msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) a : X≠M a :=
    Fin.addCases (motive:=fun a=>X≠M a)
      (fun a=>by simpa only [M,Fin.addCases_left] using Asep X xi xd a)
      (fun a=>by simpa only [M,Fin.addCases_right] using xj a) a
  have cm a : ∀ b,B.A k a≠M b := Msep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da d k a))
  have fm a : ∀ b,B.F a≠M b := Msep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have need (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A k) s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  exact history_one_retained_final_plane_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame M mg mi E act
    (B.A k) (B.am k) (B.ai k) cm ω v (B.az k) (B.l k) (B.lp k) (B.lz k) p need
    B.F B.fm B.fi fm (fun a=>B.fa a k) y yl (by omega) QI QW QP QY P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
