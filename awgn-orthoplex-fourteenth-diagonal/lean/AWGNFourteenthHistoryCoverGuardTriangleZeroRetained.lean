import AWGNFourteenthHistoricalHeadCoverOneGuardRankSixStage
import AWGNAlignedCalibratedStageZeroRetainedFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_cover_guard_triangle_zero_retained
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j : Fin B.q) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : ((e+B.k j+1)+1)+h'=7)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {T : Fin h'→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M T)
    (time : ∀ t,Stage.σ t=L.σ t) (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (Y : HistoricalCompactOn (Stage.withExactScheduleSix L.σ time) P.W0 ω v σ)
    (yz : Y.val=(fun _=>0)) (fy : ∀ a,y a=(fun _=>0))
    (am : ∀ a,A a∈base) (ai : Function.Injective A)
    (mm : ∀ a,M a∈base) (mi : Function.Injective M)
    (ma : ∀ a b,M a≠A b) (mc : ∀ a b,M a≠B.A j b) (md : ∀ a,M a≠B.D d)
    (fa : ∀ a b,B.F a≠A b) (fm : ∀ a b,B.F a≠M b)
    (ja : ∀ a b,B.A j a≠A b) (da : ∀ a,B.D d≠A a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0)
    (TI : CoordinateIndependent T) (TW : ∀ a b,dot (P.W0 a) (T b)=0)
    (ec : ∀ a b,dot (E a) (v (B.A j b))=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (ep : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (ET : ∀ a b,dot (E a) (T b)=0)
    (ct : ∀ a b,dot (v (B.A j a)) (T b)=0) (dt : ∀ a,dot (v (B.D d)) (T a)=0)
    (pt : ∀ a,dot (P.cov j).pk.val (T a)=0)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u : R) (rp : 0<r) (up : 0<u) (opp : ∀ a,X.val a+r*(P.cov j).pk.val a+u*v (B.D d) a=0)
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (cross : ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 A (B.A j) (fun _ : Fin 1=>B.D d))
      (joinVectors (Fin.cases (P.cov j).pk.val (joinVectors E (fun a : Fin (B.k j)=>v (B.A j a.succ))))
        (fun _ : Fin 1=>v (B.D d))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ X' : HistoricalCompactOn R' P.W0 ω v η,∀ a,dot (T a) X'.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  have zero (x : Fin (n+7)→R) a : dot x (y a)=0 := by rw [fy];exact AwgnFieldProjection.dot_zero_right _
  have eq : X.val=(fun a=> -(r*(P.cov j).pk.val a+coordinates (fun _ : Fin 1=>v (B.D d)) (fun _=>u) a)) := by
    funext a
    have h := opp a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    grind only
  obtain ⟨ei,ew,ey,lift,mg,ni,sep,τ,ts,L',clk⟩ :=
    B.historical_head_cover_one_guard_rank_six_stage j (fun _ : Fin 1=>d) (fun _ _ _=>Subsingleton.elim _ _)
      P K0 sp y yl L am ai ja (fun _=>da) EI EW (fun a=>zero (E a)) ec (fun a _=>eg a)
      σ ss X xz jz r (fun _=>u) rp (fun _=>up) eq ind ep (zero _) (fun _=>zero _)
  let Ra := Stage.withExactScheduleSix L.σ time
  exact aligned_calibrated_stage_zero_retained_full_span L' Ra σ τ ss ts clk Y yz (by omega) (by omega)
    mg ni mm mi (fun a b=>Ne.symm (sep _ (ma b) (mc b) (fun _=>md b) a))
    B.F B.fm B.fi (fun a=>sep _ (fa a) (B.fa a j) (fun _=>Ne.symm (B.df d a))) fm
    y yl sp P.WL P.iw P.iv rank ei ew ey TI TW (fun a=>zero (T a))
    (fun a b=>lift (T b) (pt b) (ET · b) (fun a=>ct a.succ b) (fun _=>dt b) a) (cross L')

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
