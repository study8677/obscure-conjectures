import AWGNRetainedHistoryTransportExact
import AWGNFourteenthHistoryOpposedCoverRayExact
import AWGNFourteenthAlignedHistoriesWithSpareLineCompleteExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_cover_retained_history_spare_line_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (c : Fin B.q) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : ((e+B.k c)+1)+h'=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {D : Fin h'→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,R'.σ t=L.σ t) (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (Y : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ)
    (am : ∀ i,A i∈base) (ai : Function.Injective A)
    (mm : ∀ i,M i∈base) (mi : Function.Injective M) (ma : ∀ a b,M a≠A b)
    (af : ∀ i a,B.F i≠A a) (mf : ∀ i a,B.F i≠M a)
    (ac : ∀ i a,B.A c i≠A a) (mc : ∀ i a,B.A c i≠M a)
    (ad : ∀ a,B.D d≠A a) (md : ∀ a,B.D d≠M a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0) (EY : ∀ a b,dot (E a) (y b)=0)
    (DI : CoordinateIndependent D) (DW : ∀ a b,dot (P.W0 a) (D b)=0) (DY : ∀ a b,dot (D a) (y b)=0)
    (ED : ∀ a b,dot (E a) (D b)=0)
    (et : ∀ a (u : Fin (B.k c)),dot (E a) (v (B.A c u.succ))=0)
    (dt : ∀ a (u : Fin (B.k c)),dot (D a) (v (B.A c u.succ))=0)
    (ec : ∀ a,dot (E a) (P.cov c).pk.val=0)
    (dc : ∀ a,dot (D a) (P.cov c).pk.val=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (dg : ∀ a,dot (D a) (v (B.D d))=0)
    (yE : ∀ a,dot (E a) Y.val=0)
    (xz : X.weight=0) (cz : (P.cov c).pk.weight=0)
    (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*(P.cov c).pk.val a=0)
    (cg : dot (P.cov c).pk.val (v (B.D d))=0)
    (cy : ∀ a,dot (P.cov c).pk.val (y a)=0)
    (ch : dot (P.cov c).pk.val Y.val=0)
    (fresh : ∀ (N : Nat) (C : Fin N→CentroidBlock m) (Q : Fin ((e+B.k c)+1)→Fin (n+7)→R),
      (∀ U,(∀ a,U≠A a)→(∀ a,U≠B.A c a)→∀ a,U≠C a) →
      ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame C Q,
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (D a) O.val=0)
    (left : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (appendReservedOwner M (B.D d)) (joinVectors D (fun _ : Fin 1=>v (B.D d))),
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (E a) O.val=0)
    (right : ∀ (N : Nat) (C : Fin N→CentroidBlock m) (Q : Fin (((e+B.k c)+1)+1)→Fin (n+7)→R),
      (∀ U,(∀ a,U≠A a)→(∀ a,U≠B.A c a)→U≠B.D d→∀ a,U≠C a) →
      ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame C Q,
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (D a) O.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let T := fun a : Fin (B.k c)=>v (B.A c a.succ)
  let J := joinVectors E T
  let C := entryJoin3 A (B.A c) (fun a : Fin 0=>Fin.elim0 a)
  let G (u : Fin (B.k c)) :=
    simplex_family_compact_pair_geometry (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨c,u.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have TC a : dot (T a) (P.cov c).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (G a).2.1 0 (Fin.castAdd f c)
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (G a).2.1 0 (Fin.natAdd B.q b)
  have TW a j : dot (P.W0 a) (T j)=0 :=
    (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame).2.1
      _ (B.am c j.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am c j.succ)) a
  have jI : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ EI (B.tail_independent c) et
  have mix (x : Fin (n+7)→R) (q : ∀ a,dot (E a) x=0) (r : ∀ a,dot (T a) x=0) a : dot (J a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using q a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using r a) a
  have jW a i : dot (P.W0 a) (J i)=0 := (dot_comm _ _).trans
    (mix _ (fun j=>(dot_comm _ _).trans (EW a j)) (fun j=>(dot_comm _ _).trans (TW a j)) i)
  obtain ⟨rate⟩ := (P.cov c).centered P.WL P.frame (B.am c) cz (B.lp c) (B.lm c) (B.lz c)
    (fun u t=>P.iv _ (B.am c u) t)
  obtain ⟨ui,uw,uy,lift,cm,ci,sep,τ,ts,S,clk⟩ :=
    history_retained_opposed_calibrated_stage_exact_seven L σ ss X (P.cov c).pk rate Fin.succ
      (fun _=>rfl) am (B.am c) ai (B.ai c) (fun a b=>Ne.symm (ac b a)) 0 0 K0 sp P.WL P.iw P.iv
      u up xz cz (funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))) jI jW
      (mix _ ec TC) y cy (fun a b=>mix _ (EY · b) (TY · b) a)
  let R0 := R'.withExactScheduleSix L.σ time
  let R1 := R0.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
  have tm t : R1.σ t=S.σ t := (clk t).symm
  obtain ⟨δ,ds,⟨X'⟩⟩ := S.compactOn_some P.WL cm ci sp ω v P.iw P.iv
  obtain ⟨Y',yy,_⟩ := Y.alignRetainedAfterExactStage S R0 τ ss ts clk δ ds
  let Y'' : HistoricalCompactOn (R1.withExactScheduleSix S.σ tm) P.W0 ω v δ := Y'
  have y'' : Y''.val=Y.val := yy
  exact B.aligned_histories_with_spare_line_complete_exact d P K0 sp y yl rank S R1 tm δ ds X' Y''
    cm ci mm mi (fun a=>sep _ (ma a) (fun b=>Ne.symm (mc b a)))
    (fun a=>sep _ (af a) (fun b=>B.fa a c b)) mf (sep _ ad (B.da d c)) md
    ui uw uy DI DW DY (fun a j=>
      lift (D j) ((dot_comm _ _).trans (dc j)) (mix _ (ED · j) (fun b=>(dot_comm _ _).trans (dt j b))) a)
    (lift _ cg (mix _ eg (fun a=>B.ed c a.succ d))) dg (fresh _ _ _ sep S δ ds X') (fun a=>by
      rw [y'']
      exact lift _ ch (mix _ yE (fun j=>Y.orthogonalPositiveCore (B.A c) (B.am c) (B.az c) mc (B.l c) (B.lp c) (B.lz c) j.succ)) a)
    (by
      intro Stage η es O _ _ _ a
      apply right _ _ _ _ Stage η es O a
      intro W wa wc wd j
      exact Fin.addCases (motive:=fun j=>W≠appendReservedOwner C (B.D d) j)
        (fun j=>by simpa only [appendReservedOwner,Fin.addCases_left] using sep W wa wc j)
        (fun j=>by simpa only [appendReservedOwner,Fin.addCases_right] using wd) j)
    (by
      intro Stage η es O χ hs tc j
      have sepM W (wm : ∀ a,W≠M a) (wd : W≠B.D d) a : W≠appendReservedOwner M (B.D d) a :=
        Fin.addCases (motive:=fun a=>W≠appendReservedOwner M (B.D d) a)
          (fun a=>by simpa only [appendReservedOwner,Fin.addCases_left] using wm a)
          (fun a=>by simpa only [appendReservedOwner,Fin.addCases_right] using wd) a
      have ad' a := sepM (A a) (fun i=>Ne.symm (ma i a)) (Ne.symm (ad a))
      have cd' a := sepM (B.A c a) (mc a) (Ne.symm (B.da d c a))
      let ψ := fun t=>τ (δ (χ t))
      have ps := strict_steps_compose_sequences τ (fun t=>δ (χ t)) ts (strict_steps_compose_sequences δ χ ds hs)
      have tm t : L.σ (σ (ψ t))=Stage.σ (η t) := (clk (δ (χ t))).symm.trans (tc t)
      have cc := B.history_opposed_cover_ray_cross_exact c P sp L σ X xz cz u up opp am ad' cd' Stage η es O ψ ps tm
      exact lift _ cc (mix _ (left Stage η es O)
        (fun a=>O.orthogonalPositiveCore (B.A c) (B.am c) (B.az c) cd' (B.l c) (B.lp c) (B.lz c) a.succ)) j)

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
