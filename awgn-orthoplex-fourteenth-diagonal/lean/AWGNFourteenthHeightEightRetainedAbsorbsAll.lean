import AWGNFourteenthSomeGuardsRetainedAbsorbsLast
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNFourteenthLastDisjointTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_retained_absorbs_all_disjoint {m n f h zc b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin b→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j+zc+b=6) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin zc→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (c : Fin b→R) (cp : ∀ k,0<c k)
    (relB : (P.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)))
    (gA : ∀ k,dot (v (B.D (l k))) (P.cov i).pk.val=0)
    (gY : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' : (P'.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) c u)) := relB
  obtain ⟨J⟩ := B.low_some_guards_initial_activation j i (Ne.symm ij) l li P' jl c cp relB' gA K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss) gY
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i d
  let C := B.activatesSomeSites j l
  let E := B.activatesSomeProbes i d
  let F := B.activatesSomeProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using H.jdis a b)
    (fun k=>by simpa only [C,A,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using H.ddis (l k) (fun u=>dl u k) b) a
  have gl k a : B.D (l k)≠A a := H.ddis (l k) (fun u=>dl u k) a
  have gd k a : B.D (d k)≠C a := Fin.addCases (motive:=fun a=>B.D (d k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da (d k) j a)
    (fun u=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using
      (show B.D (d k)≠B.D (l u) from fun eq=>dl k u (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro k
      simpa only [F,E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guard_family_seven B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,F,P',FourteenthVariableSimplexFrameSevenResidual.rebase] using J.pW u a) a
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
  have dim : (B.k i+zc)+(B.k j+b)=6 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven L R' time σ ss X PB (by omega) (by omega) H.mem J.mem H.inj J.inj
    dis B.F B.fm B.fi H.fdis J.fdis y yl dim efI efW efx efq efy P.WL sp P.iw P.iv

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
