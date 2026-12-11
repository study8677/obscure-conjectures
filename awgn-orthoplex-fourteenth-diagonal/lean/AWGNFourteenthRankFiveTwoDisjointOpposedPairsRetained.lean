import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_two_disjoint_opposed_pairs_retained {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l m₀ : Fin B.q) (_ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (mi : m₀≠i) (mj : m₀≠j) (mk : m₀≠k) (ml : m₀≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : ((B.k i+B.k j)+(B.k k+B.k l))+B.k m₀=5)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn (H.stageAfter sp 0) P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  let L := H.stageAfter sp 0
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let A := B.opposedSites i j
  let M := B.opposedSites k l
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  have jA z (zi : z≠i) (zj : z≠j) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj a b) b
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l
    (jA k (Ne.symm ik) (Ne.symm jk)) (jA l (Ne.symm il) (Ne.symm jl)) kz lz r rp cd sp
  have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Ra' δ ds Y i j
    (jM i ik il) (jM j jk jl) iz jz u up ab sp
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tq z (b : Fin (B.k z)) : dot (v (B.A z b.succ)) (P.cov j).pk.val=0 := by
    simpa only [Fin.addCases_left] using (tailGeom z).2.1 b (Fin.castAdd f j)
  have Eo z (zi : i≠z) (zj : j≠z) a (b : Fin (B.k z)) : dot (E a) (v (B.A z b.succ))=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b.succ))=0)
      ((dot_comm _ _).trans (tq z b)) ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b.succ))=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z zi a.succ b.succ)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z zj a.succ b.succ) a
  have ED a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (H.pOther a l (Ne.symm il) (Ne.symm jl))
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using Eo k ik jk a b)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using Eo l il jl a b) b) b
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xe'] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jA k (Ne.symm ik) (Ne.symm jk) a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using jA l (Ne.symm il) (Ne.symm jl) a b) a
  let T := fun a : Fin (B.k m₀)=>v (B.A m₀ a.succ)
  let V := joinVectors J T
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am m₀ b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am m₀ b.succ)) a
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom m₀).2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom m₀).2.1 a (Fin.castAdd f b)
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using Eo m₀ (Ne.symm mi) (Ne.symm mj) a b)
    (fun a=>by
      simp only [J,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (D a) (T b)=0) ((dot_comm _ _).trans (TC b l))
        (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (T b)=0)
          (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left,T]
            using B.ao k m₀ (Ne.symm mk) a.succ b.succ)
          (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right,T]
            using B.ao l m₀ (Ne.symm ml) a.succ b.succ) a) a) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent m₀) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jA m₀ mi mj)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk ml)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have Jc a : dot (J a) (P.cov m₀).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov m₀).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pOther a m₀ mi mj)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pOther a m₀ mk ml) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  exact aligned_two_history_cover_full_span_terminal_seven La Ra time δ ds X' Y
    H.mem RH.mem ma (B.A m₀) (B.am m₀) (jA m₀ mi mj) (jM m₀ mk ml) (P.cov m₀).pk
    B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl T (by omega) VI VW
    (ext _ JX ax) (ext _ JZ az) (ext _ Jc (TC · m₀)) (fun a b=>ext _ (JY · b) (TY · b) a)
    P.WL sp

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
