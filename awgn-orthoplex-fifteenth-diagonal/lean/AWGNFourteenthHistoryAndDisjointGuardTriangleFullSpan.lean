import AWGNFourteenthMixedTriangleThenPurePairFullSpan
import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthPureTriangleHistoricalSponsorCross
import AWGNFourteenthRankFivePureThenCoverGuard
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_and_disjoint_guard_triangle_full_span {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+(B.k i+B.k j+1+1)=7)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ap : 0<a) (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (id0 : ∀ u a,B.A i u≠A a) (jd : ∀ u a,B.A j u≠A a) (gd : ∀ a,B.D d≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (eir : ∀ a b,dot (E a) (v (B.A i b))=0)
    (ejr : ∀ a b,dot (E a) (v (B.A j b))=0)
    (egr : ∀ a,dot (E a) (v (B.D d))=0)
    (ejp : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (cross : ∀ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)) (B.guardTriangleNormals P i j d),
      ∀ (δ : Nat→Nat), StrictSteps δ → ∀ Y : HistoricalCompactOn L' P.W0 ω v δ,
      ∀ a,dot (E a) Y.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Ps := P.rebase τ ts
  have ly a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) τ ts
  obtain ⟨DI,DW,lift,mg,mi,sep0,⟨H⟩⟩ :=
    B.rank_guard_triple_general_stage Ps i j ij d iz jz tri ind K0 (fun t=>sp (τ t)) y ly
  let D := B.guardTriangleNormals P i j d
  have mf a := sep0 (B.F a) (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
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
  let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
  let J := joinVectors E D
  have sep a b : M a≠A b := by
    refine Fin.addCases (motive:=fun a=>M a≠A b) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>M (Fin.castAdd 1 a)≠A b) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using id0 a b
      · intro a;simpa only [M,entryJoin3_middle] using jd a b
    · intro a;simpa only [M,entryJoin3_right] using gd b
  have xD a : dot (D a) X.val=0 := B.guard_triangle_historical_cross P i j d iz jz tri L σ ss X id0 jd gd sp a
  have yE := cross Ra' δ ds Y
  have ed a b : dot (E a) (D b)=0 := (dot_comm _ _).trans (lift (E a)
    ((dot_comm _ _).trans (ejp a)) ((dot_comm _ _).trans (egr a))
    (fun t=>(dot_comm _ _).trans (eir a t.succ)) (fun t=>(dot_comm _ _).trans (ejr a t.succ)) b)
  let g (z : Fin B.q) (b : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,b⟩) (fun t=>t) (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have my z b a : dot (v (B.A z b)) (y a)=0 := by
    simpa only [Fin.addCases_right] using (g z b).2.1 0 (Fin.natAdd B.q a)
  have DY a b : dot (D a) (y b)=0 := lift _ (qy b) (dy b) (fun a=>my i a.succ b) (fun a=>my j a.succ b) a
  have ji := AwgnFieldProjection.independent_orthogonal_join E D ei DI ed
  have jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simp only [J,joinVectors,Fin.addCases_right];exact DW a b) b
  have jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using DY a b) a
  have jx a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simp only [J,joinVectors,Fin.addCases_right]; exact xD a) a
  have jz a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simp only [J,joinVectors,Fin.addCases_right];exact Y.orthE a) a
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
