import AWGNAlignedTwoHistoryNoSpareLineSix
import AWGNTenthLastDisjointTerminalSixResidual
import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNTenthSecondaryOldPairFinishSixResidual
import AWGNTwoPreparedCompactDimTargets
import AWGNTwoHistoryCompactAlignment
import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNTenthAfterLastOldAbsorbsSpare
import AWGNTwoPreparedCompactDimTargets
import AWGNPositiveNonacuteTripleBasis
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 76000000 in
theorem LowOneGuardInitialActivationSixResidual.three_tail_disjoint_activation_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} 
    {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+6)→R}
    (H : LowOneGuardInitialActivationSixResidual B i j d P y) (l : Fin B.b) (ij : i≠j) (dl : d≠l) (rank : B.k i+B.k j=3)
    (r c : R) (rp : 0<r) (cp : 0<c) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (relA : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0)
    (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1) := by
  classical
  obtain ⟨J,_,_,_,_,disjoint,probeOr⟩ := H.align_second_disjoint_guard l ij dl c cp jz relB K0 sp yl
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesOneSites i d
  let C := B.activatesOneSites j l
  let E := B.activatesOneProbes i d
  let F := B.activatesOneProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Ne.symm (disjoint b a)
  have cm a : C a∈base := J.mem a
  have fi' b a : B.F b≠C a := J.fdis b a
  have gl a : B.D l≠A a := by
    have D0 : C (Fin.natAdd (B.k j+1) (0:Fin 1))=B.D l := by
      simp only [C,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right]
    exact D0 ▸ dis _ a
  have gd a : B.D d≠C a := by
    have D0 : A (Fin.natAdd (B.k i+1) (0:Fin 1))=B.D d := by
      simp only [A,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right]
    exact D0 ▸ disjoint _ a
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guardSixResidual B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guardSixResidual B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,TenthVariableSimplexFrameSixResidual.rebase] using J.pW u a) a
  have efy a b : dot (EF a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (EF a) (y b)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pY a b) a
  have efx a : dot (EF a) x=0 := Fin.addCases (motive:=fun a=>dot (EF a) x=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using xd a) a
  have efq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using yd a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have dim : (B.k i+1)+(B.k j+1)=5 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  exact aligned_two_history_no_spare_terminal_six L R' time σ ss X PB H.mem J.mem H.inj J.inj
    dis B.F B.fm B.fi H.fdis fi' y yl dim efI efW efx efq efy P.WL sp P.iw P.iv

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
