import AWGNFourteenthGuardTriangleHistoricalCross
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.guardTriangleNormals {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (d : Fin B.b) : Fin (B.k i+B.k j+1+1)→Fin (n+7)→R :=
  Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
    (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_triangle_then_pure_pair_full_span {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    {A : Fin a→CentroidBlock m}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A
      (B.guardTriangleNormals P i j d))
    (ag : ∀ a,A a∈base) (ai : Function.Injective A) (ap : 0<a)
    (fa : ∀ u a,B.F u≠A a)
    (ka : ∀ u a,B.A k u≠A a) (la : ∀ u a,B.A l u≠A a)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : ((B.k i+B.k j)+(B.k k+B.k l))=4)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (EW : ∀ a b,dot (P.W0 a) (B.guardTriangleNormals P i j d b)=0)
    (EI : CoordinateIndependent (B.guardTriangleNormals P i j d))
    (EY : ∀ a b,dot (B.guardTriangleNormals P i j d a) (y b)=0)
    (ek : ∀ a b,dot (B.guardTriangleNormals P i j d a) (v (B.A k b))=0)
    (el : ∀ a b,dot (B.guardTriangleNormals P i j d a) (v (B.A l b))=0)
    (pl : ∀ a,dot (B.guardTriangleNormals P i j d a) (P.cov l).pk.val=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let M := B.opposedSites k l
  let E := B.guardTriangleNormals P i j d
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da d k b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da d l b) b
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l ka la kz lz r rp cd sp
  have yE := B.guard_triangle_historical_cross P i j d iz jz tri Ra' δ ds Y
    (jM i ik il) (jM j jk jl) dM sp
  have ED a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (pl a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using ek a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using el a b.succ) b) b
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ EI RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using EY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xe'] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,E,guardTriangleNormals,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using ka a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using la a b) a
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven La Ra time δ ds X' Y
    ap (by omega) ag RH.mem ai RH.inj ma B.F B.fm B.fi fa RH.fdis y yl
    (by omega) Ji JW JX JZ JY P.WL sp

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
