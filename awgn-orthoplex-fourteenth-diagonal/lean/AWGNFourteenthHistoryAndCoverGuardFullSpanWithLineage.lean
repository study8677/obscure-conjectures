import AWGNFourteenthRankFivePureThenCoverGuard
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_and_cover_guard_full_span_with_lineage {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (l z : Fin B.q) (lz : l≠z) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+B.k l=6)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ap : 0<a) (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ u a,B.A l u≠A a) (da : ∀ a,B.D d≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (er : ∀ a b,dot (E a) (v (B.A l b))=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (wz : (P.cov l).pk.weight=0) (u : R) (up : 0<u) (opp : ∀ a,(P.cov l).pk.val a+u*v (B.D d) a=0)
    (cross : ∀ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites l d) (B.activatesOneProbes l d),
      ∀ (δ : Nat→Nat), StrictSteps δ → ∀ Y : HistoricalCompactOn L' P.W0 ω v δ,
      ∀ φ : Nat→Nat,StrictSteps φ → (∀ t,L'.σ (δ t)=L.σ (φ t)) →
      ∀ a,dot (E a) Y.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Ps := P.rebase τ ts
  have ly a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) τ ts
  obtain ⟨H⟩ := B.low_one_guard_initial_activation l z lz d Ps wz u up opp K0 (fun t=>sp (τ t)) y ly
  let φ := fun t=>σ (H.stage.σ t)
  have fs : StrictSteps φ := strict_steps_compose_sequences σ H.stage.σ ss H.stage.ss
  let La := L.alongSixResidual φ fs
  let Ra := H.stage.unbaseSixResidual (fr:=P.frame) τ ts
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  let η := fun t=>H.stage.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences H.stage.σ δ H.stage.ss ds
  let Xs := X.along η es
  let X' : HistoricalCompactOn La P.W0 ω v δ :=
    ⟨Xs.weight,Xs.val,Xs.block,Xs.limW,Xs.limV,Xs.global,Xs.mass,Xs.orthW,Xs.orthE,Xs.polar⟩
  let D := B.activatesOneProbes l d
  let M := B.activatesOneSites l d
  let J := joinVectors E D
  have sep a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using ld a b)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using da b) a
  have xD := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X l d ld da wz u up opp sp
  let ξ := fun t=>φ (δ t)
  have xs : StrictSteps ξ := strict_steps_compose_sequences φ δ fs ds
  have clk t : Ra'.σ (δ t)=L.σ (ξ t) := rfl
  have yE := cross Ra' δ ds Y ξ xs clk
  have ed a b : dot (E a) (D b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
    (fun b=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using er a b.succ)
    (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using eg a) b
  have ji := AwgnFieldProjection.independent_orthogonal_join E D ei H.pInd ed
  have jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [J,D,joinVectors,Fin.addCases_right,Ps,FourteenthVariableSimplexFrameSevenResidual.rebase] using H.pW a b) b
  have jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using H.pY a b) a
  have jx a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simp only [J,joinVectors,Fin.addCases_right]; exact xD a) a
  have jz a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven La Ra time δ ds X' Y
    ap (by omega) ag H.mem ai H.inj sep B.F B.fm B.fi fd H.fdis y yl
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
