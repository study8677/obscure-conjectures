import AWGNFourteenthPureTriangleHistoricalSponsorCross
import AWGNFourteenthRankFivePureThenCoverGuard
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_and_disjoint_pure_triangle_full_span {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+(((B.k (I 0)+B.k (I 1))+B.k (I 2))+1+1)=7)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ap : 0<a) (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (dis : ∀ i u a,B.A (I i) u≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (er : ∀ a i b,dot (v (B.A (I i) b)) (E a)=0)
    (ep : ∀ a i,dot (P.cov (I i)).pk.val (E a)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (Iz : ∀ i,(P.cov (I i)).pk.weight=0) (c : Fin 3→R) (cp : ∀ i,0<c i)
    (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    (cross : ∀ (D : Fin (((B.k (I 0)+B.k (I 1))+B.k (I 2))+1+1)→Fin (n+7)→R),
      ∀ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A (I 0)) (B.A (I 1)) (B.A (I 2))) D,
      ∀ (δ : Nat→Nat), StrictSteps δ → ∀ Y : HistoricalCompactOn L' P.W0 ω v δ,
      ∀ a,dot (E a) Y.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Ps := P.rebase τ ts
  have ly a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) τ ts
  obtain ⟨D,DI,DW,DY,_DT,_DC,lift,mg,mi,mf,_ms,⟨H⟩⟩ :=
    B.pure_triangle_calibrated_stage_cross_seven Ps I Ii Iz c cp cz K0 (fun t=>sp (τ t)) y ly
  let φ := fun t=>σ (H.σ t)
  have fs : StrictSteps φ := strict_steps_compose_sequences σ H.σ ss H.ss
  let La := L.alongSixResidual φ fs
  let Ra := H.unbaseSixResidual (fr:=P.frame) τ ts
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL mg mi sp ω v P.iw P.iv
  let η := fun t=>H.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences H.σ δ H.ss ds
  let Xs := X.along η es
  let X' : HistoricalCompactOn La P.W0 ω v δ :=
    ⟨Xs.weight,Xs.val,Xs.block,Xs.limW,Xs.limV,Xs.global,Xs.mass,Xs.orthW,Xs.orthE,Xs.polar⟩
  let M := entryJoin3 (B.A (I 0)) (B.A (I 1)) (B.A (I 2))
  let J := joinVectors E D
  have sep a b : M a≠A b := by
    refine Fin.addCases (motive:=fun a=>M a≠A b) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>M (Fin.castAdd (B.k (I 2)+1) a)≠A b) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using dis 0 a b
      · intro a;simpa only [M,entryJoin3_middle] using dis 1 a b
    · intro a;simpa only [M,entryJoin3_right] using dis 2 a b
  obtain ⟨xt,xr⟩ := B.pure_triangle_historical_sponsor_cross P I Iz c cp cz L σ ss X dis sp
  have xD a : dot (D a) X.val=0 := lift X.val xt xr a
  have yE := cross D Ra' δ ds Y
  have ed a b : dot (E a) (D b)=0 := (AwgnFieldProjection.dot_comm _ _).trans (lift (E a) (ep a) (er a) b)
  have ji := AwgnFieldProjection.independent_orthogonal_join E D ei DI ed
  have jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,Ps,FourteenthVariableSimplexFrameSevenResidual.rebase] using DW a b) b
  have jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using DY a b) a
  have jx a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simp only [J,joinVectors,Fin.addCases_right]; exact xD a) a
  have jz a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven La Ra time δ ds X' Y
    ap (by omega) ag mg ai mi sep B.F B.fm B.fi fd mf y yl
    (by omega) ji jw jx jz jy P.WL sp

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
