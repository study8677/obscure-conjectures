import AWGNFourteenthBothGuardsHistoricalCross
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.both_guards_two_retained_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (dim : (B.k i+B.b)+(B.k j+B.k k+1)=6)
    (L : LowAllGuardsInitialActivationSevenResidual B i j P y)
    (kd : ∀ u l,B.A k u≠B.activatesAllSites i l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn (L.stage.castSites (B.allSitesSuccLen i)) P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : Fin B.b→R) (rp : ∀ a,0<r a)
    (bal : (P.cov i).pk.val=(fun j=> -(coordinates (fun a=>v (B.D a)) r j)))
    (jz : (P.cov j).pk.weight=0) (kz : (P.cov k).pk.weight=0)
    (c : R) (cp : 0<c) (opp : ∀ u,(P.cov j).pk.val u+c*(P.cov k).pk.val u=0)
    (Ek : ∀ a,dot (B.activatesAllProbes i a) (P.cov k).pk.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let A' := L.stage.castSites (B.allSitesSuccLen i)
  let cast (u : Fin ((B.k i+B.b)+1)) := Fin.cast (B.allSitesSuccLen i).symm u
  let E := B.activatesAllProbes i
  let D := B.opposedProbes j k (P.cov k).pk.val
  let M := B.opposedSites j k
  have ag a : B.activatesAllSites i (cast a)∈base := L.mem _
  have ai : Function.Injective (fun a=>B.activatesAllSites i (cast a)) := by
    intro a b eq
    exact Fin.ext (congrArg (fun z : Fin ((B.k i+1)+B.b)=>z.val) (L.inj eq))
  obtain ⟨H⟩ := B.pair_opposed_initial_blend j k jk P jz kz c cp opp K0 sp y yl
  let Rbase := H.stageAfter sp 0
  have schedule t : Rbase.σ t=t+H.J := rfl
  obtain ⟨L',R',time,X',xeq,_⟩ := align_historical_offset_activation A' Rbase H.J schedule σ ss X
  let Rt := R'.withExactScheduleSix L'.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Rt.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  let X'' := X'.along δ ds
  have xeq' : X''.val=X.val := xeq
  have mj a b : B.A i a≠M b := Fin.addCases (motive:=fun b=>B.A i a≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis i j ij a b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis i k ik a b) b
  have md a b : B.D a≠M b := Fin.addCases (motive:=fun b=>B.D a≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da a j b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da a k b) b
  have sep b a : M b≠B.activatesAllSites i (cast a) := Fin.addCases
    (motive:=fun b=>M b≠B.activatesAllSites i (cast a))
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using L.jdis b (cast a))
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using kd b (cast a)) b
  have yE := B.all_guards_historical_cross i P iz r rp bal Rt δ ds Y mj md sp
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P A' σ ss X j k
    (fun a b=>L.jdis a (cast b)) (fun a b=>kd a (cast b)) jz kz c cp opp sp
  have orth l (il : i≠l) a u : dot (E a) (v (B.A l u))=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v (B.A l u))=0)
      (fun a=>by simpa only [E,activatesAllProbes,joinVectors,Fin.addCases_left] using B.ao i l il a.succ u)
      (fun a=>by
        simp only [E,activatesAllProbes,joinVectors,Fin.addCases_right,dot_comm (v (B.D a))]
        exact B.ed l u a) a
  have Eo a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (Ek a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using orth j ij a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using orth k ik a b.succ) b) b
  let N := joinVectors E D
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd H.pInd Eo
  have NW a b : dot (P.W0 a) (N b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using H.pW a b) b
  have NX b : dot (N b) X''.val=0 :=
    Fin.addCases (motive:=fun b=>dot (N b) X''.val=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left,xeq'] using X.orthE b)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right,xeq'] using xD b) b
  have NY b : dot (N b) Y.val=0 :=
    Fin.addCases (motive:=fun b=>dot (N b) Y.val=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using yE b)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using Y.orthE b) b
  have NF b a : dot (N b) (y a)=0 :=
    Fin.addCases (motive:=fun b=>dot (N b) (y a)=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using L.pY b a)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using H.pY b a) b
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven L' R' time δ ds X'' Y
    (by omega) (by omega) ag H.mem ai H.inj sep B.F B.fm B.fi (fun a b=>L.fdis a (cast b)) H.fdis y yl
    dim Ni NW NX NY NF P.WL sp P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
