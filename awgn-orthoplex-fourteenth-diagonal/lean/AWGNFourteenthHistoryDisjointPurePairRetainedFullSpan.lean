import AWGNAlignedTwoHistoryCoverFullSpanSeven
import AWGNThreePlaneOpposedPairOrientation
import AWGNFourteenthHistoryTwoCoversRankSixLine
import AWGNFourteenthHistoryOneCoverOpposedWithRetainedFullSpan
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivationWithLineage
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_disjoint_pure_pair_retained_full_span {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j k l : Fin B.q) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+(B.k j+B.k k+1))+B.k l=7)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ i,A i∈base) (_ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ u l,B.A k u≠A l)
    (ld : ∀ u a,B.A l u≠A a) (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (E a) (v (B.A k u))=0)
        (lE : ∀ a u,dot (E a) (v (B.A l u))=0)
    (Ek : ∀ a,dot (E a) (P.cov k).pk.val=0) (El : ∀ a,dot (E a) (P.cov l).pk.val=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (jz : (P.cov j).pk.weight=0) (kz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (opp : ∀ a,(P.cov j).pk.val a+u*(P.cov k).pk.val a=0)
    (historical_cross : ∀ δ : Nat→Nat,∀ _ds : StrictSteps δ,
      ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites j k) (B.opposedProbes j k (P.cov k).pk.val),
      ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ S : Nat→Nat,StrictSteps S → (∀ t,R'.σ (δ t)=L.σ (S t)) → ∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨H⟩ := B.pair_opposed_initial_blend j k jk P jz kz u up opp K0 sp y yl
  let M := B.opposedSites j k
  let D := B.opposedProbes j k (P.cov k).pk.val
  let Q := H.stageAfter sp 0
  have off t : Q.σ t=t+H.J := rfl
  obtain ⟨La,Ra,time,⟨q,qs,qt⟩,Xa,xe,_⟩ := align_historical_offset_activation_with_lineage L Q H.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X j k jd kd jz kz u up opp sp
  let S := fun t=>σ (q (δ t))
  have Sst : StrictSteps S := strict_steps_compose_sequences σ _ ss (strict_steps_compose_sequences q δ qs ds)
  have Sclock t : Ra'.σ (δ t)=L.σ (S t) := qt (δ t)
  have yE := historical_cross δ ds Ra' Y S Sst Sclock
  have ed a b : dot (E a) (D b)=0 := Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (Ek a)
    (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
      (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using jE a b.succ)
      (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using kE a b.succ) b) b
  let N := joinVectors E D
  have ni := AwgnFieldProjection.independent_orthogonal_join E D ei H.pInd ed
  have nw a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using H.pW a b) b
  have mx (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (d : ∀ a,dot (D a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using d a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jd a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using kd a b) a
  let T := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let V := joinVectors N T
  let g (z : Fin B.q) (a : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,a⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp a z : dot (T a) (P.cov z).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (g l a.succ).2.1 0 (Fin.castAdd f z)
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (g l a.succ).2.1 0 (Fin.natAdd B.q b)
  have lt b a : B.A l b≠M a := Fin.addCases (motive:=fun a=>B.A l b≠M a)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis l j (Ne.symm jl) b a)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis l k (Ne.symm kl) b a) a
  have dT a b : dot (D a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (D a) (T b)=0) ((dot_comm _ _).trans (tp b k))
      (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (T b)=0)
        (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao j l jl a.succ b.succ)
        (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k l kl a.succ b.succ) a) a
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ ni (B.tail_independent l)
    (fun a b=>mx _ (fun a=>lE a b.succ) (fun a=>dT a b) a)
  have phys := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phys.2.1 _ (B.am l b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am l b.succ)) a
  have vw a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using nw a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using tw a b) b
  have ext x (n : ∀ a,dot (N a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using n a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using t a) a
  have tx a : dot (T a) X'.val=0 := X'.orthogonalPositiveCore (B.A l) (B.am l) (B.az l) ld (B.l l) (B.lp l) (B.lz l) a.succ
  have tz a : dot (T a) Y.val=0 := Y.orthogonalPositiveCore (B.A l) (B.am l) (B.az l) lt (B.l l) (B.lp l) (B.lz l) a.succ
  exact aligned_two_history_cover_full_span_terminal_seven La Ra time δ ds X' Y ag H.mem ma
    (B.A l) (B.am l) ld lt (P.cov l).pk B.F B.fm B.fi fd H.fdis (fun a=>B.fa a l)
    y yl T rank vi vw (ext _ (mx _ X'.orthE (by simpa only [xe'] using xD)) tx)
    (ext _ (mx _ yE Y.orthE) tz) (ext _ (mx _ El (fun a=>H.pOther a l (Ne.symm jl) (Ne.symm kl))) (tp · l))
    (fun a b=>ext _ (mx _ (ey · b) (H.pY · b)) (ty · b) a) P.WL sp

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
