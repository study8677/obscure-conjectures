import AWGNFourteenthBothGuardsHistoricalCross
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.successive_guards_two_retained_terminal {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (j k : Fin B.q) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (dim : e+(B.k j+B.k k+1)=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ u l,B.A k u≠A l)
    (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (E a) (v (B.A k u))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (cross : ∀ {b g : Nat} {C : Fin b→CentroidBlock m} {D : Fin g→Fin (n+7)→R}
        (U : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame C D)
        (δ : Nat→Nat) (_ds : StrictSteps δ) (Y : HistoricalCompactOn U P.W0 ω v δ),
        (∀ x u,A x≠C u) → ∀ z,dot (E z) Y.val=0)
    (jz : (P.cov j).pk.weight=0) (kz : (P.cov k).pk.weight=0)
    (c : R) (cp : 0<c) (opp : ∀ u,(P.cov j).pk.val u+c*(P.cov k).pk.val u=0)
    (Ek : ∀ a,dot (E a) (P.cov k).pk.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let D := B.opposedProbes j k (P.cov k).pk.val
  let M := B.opposedSites j k
  obtain ⟨H⟩ := B.pair_opposed_initial_blend j k jk P jz kz c cp opp K0 sp y yl
  let Rbase := H.stageAfter sp 0
  have schedule t : Rbase.σ t=t+H.J := rfl
  obtain ⟨L',R',time,X',xeq,_⟩ := align_historical_offset_activation L Rbase H.J schedule σ ss X
  let Rt := R'.withExactScheduleSix L'.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Rt.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  let X'' := X'.along δ ds
  have xeq' : X''.val=X.val := xeq
  have sep b a : M b≠A a := Fin.addCases
    (motive:=fun b=>M b≠A a)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using jd b a)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using kd b a) b
  have yE := cross Rt δ ds Y (fun a b=>Ne.symm (sep b a))
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X j k
    jd kd jz kz c cp opp sp
  have Eo a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (Ek a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using jE a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using kE a b.succ) b) b
  let N := joinVectors E D
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ ei H.pInd Eo
  have NW a b : dot (P.W0 a) (N b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using ew a b)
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
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using ey b a)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using H.pY b a) b
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven L' R' time δ ds X'' Y
    (by omega) (by omega) ag H.mem ai H.inj sep B.F B.fm B.fi fd H.fdis y yl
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
