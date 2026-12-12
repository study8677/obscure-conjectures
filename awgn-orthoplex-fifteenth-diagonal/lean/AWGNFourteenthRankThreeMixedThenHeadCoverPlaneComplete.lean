import AWGNFourteenthHistoryRetainedCoverTwoGuardsPlaneCompleteExact
import AWGNFourteenthHistoryOpposedCoverRayExact
import AWGNFourteenthRankThreeDisjointTriangleAndMixedPairRetainedComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 27000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_then_head_cover_plane_complete
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ j k : Fin B.q) (ji : j≠i) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : (B.k i+B.k j)+B.k k=3)
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,X.val a+r*(P.cov j).pk.val a=0)
    (jk : dot (P.cov j).pk.val (P.cov k).pk.val=0) (jy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (jg : ∀ b,dot (P.cov j).pk.val (v (B.D (G b)))=0)
    (dg : ∀ b,dot (v (B.D d)) (v (B.D (G b)))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨Jp⟩ := B.low_one_guard_initial_activation i j (Ne.symm ji) d P iz u up ab K0 sp y yl
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) d P iz u up ab K0 sp y yl
  let A := B.activatesOneSites i d
  let E := B.activatesOneProbes i d
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let Rn := joinVectors E T
  have tI := AwgnFieldProjection.independent_orthogonal_join E T H.pInd (B.tail_independent j)
    (fun a b=>Jp.pTail a b.succ)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wt C (cm : C∈base) a : dot (P.W0 a) (v C)=0 := geom.2.1 _ cm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ cm) a
  have tW a b : dot (P.W0 a) (Rn b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Rn b)=0)
    (fun b=>by simpa only [Rn,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [Rn,joinVectors,Fin.addCases_right,T] using wt _ (B.am j b.succ) a) b
  have mix x (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (Rn a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Rn a) x=0)
      (fun a=>by simpa only [Rn,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [Rn,joinVectors,Fin.addCases_right] using t a) a
  let geo z a := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have mp z a c : dot (v (B.A z a)) (P.cov c).pk.val=0 :=
    by simpa only [Fin.addCases_left] using (geo z a).2.1 0 (Fin.castAdd f c)
  have my z a c : dot (v (B.A z a)) (y c)=0 :=
    by simpa only [Fin.addCases_right] using (geo z a).2.1 0 (Fin.natAdd B.q c)
  have cancel : X.val=(fun a=> -(r*(P.cov j).pk.val a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  obtain ⟨rate⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun a b=>P.iv _ (B.am j a) b)
  obtain ⟨EI,EW,EY,lift,mem,inj,sep,τ,ts,L',clk⟩ :=
    history_retained_opposed_calibrated_stage_exact_seven H.stage σ ss X (P.cov j).pk rate Fin.succ
      (fun _=>rfl) H.mem (B.am j) H.inj (B.ai j) (fun a b=>Ne.symm (Jp.jdis b a)) 0 0 K0 sp P.WL P.iw P.iv
      r rp xz jz cancel tI tW (mix _ Jp.pJ (fun a=>mp j a.succ j)) y jy
      (fun a b=>mix _ (H.pY · b) (fun a=>my j a.succ b) a)
  let A' := entryJoin3 A (B.A j) (fun a : Fin 0=>Fin.elim0 a)
  have eras b a : dot (E a) (v (B.D (G b)))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D (G b)))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (G b))
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dg b) a
  have ga b a : B.D (G b)≠A a := Fin.addCases (motive:=fun a=>B.D (G b)≠A a)
    (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da (G b) i a)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>gd b (B.di h)) a
  have oldI a : A (Fin.castAdd 1 a)=B.A i a := by simp only [A,activatesOneSites,Fin.addCases_left]
  have oldD : A (Fin.natAdd (B.k i+1) (0:Fin 1))=B.D d := by simp only [A,activatesOneSites,Fin.addCases_right]
  exact B.history_retained_cover_two_guards_plane_complete_exact k i ki G Gi P K0 sp y yl (by omega)
    L' mem inj (fun a=>sep _ (H.fdis a) (B.fa a j))
    (fun a=>sep _ (Kp.jdis a) (B.dis k j kj a)) (fun a=>sep _ (ga a) (B.da (G a) j))
    EI EW EY (fun a b=>lift _ ((dot_comm _ _).trans (mp k b j))
      (mix _ (fun a=>Kp.pTail a b) (fun a=>B.ao j k (Ne.symm kj) a.succ b)) a)
    (lift _ jk (mix _ Kp.pJ (fun a=>mp j a.succ k)))
    (fun a b=>lift _ (jg b) (mix _ (eras b) (fun a=>B.ed j a.succ (G b))) a) (by
      intro b e' M F Stage η es XX χ hs clock out a
      have oldSep u v : A u≠M v := by
        intro h
        exact out (Fin.castAdd 0 (Fin.castAdd (B.k j+1) u)) v
          (by simpa only [A',entryJoin3_left] using h)
      have newSep u v : B.A j u≠M v := by
        intro h
        exact out (Fin.castAdd 0 (Fin.natAdd (B.k i+1+1) u)) v
          (by simpa only [A',entryJoin3_middle] using h)
      have iSep u v : B.A i u≠M v := by rw [←oldI]; exact oldSep _ _
      have dSep v : B.D d≠M v := by rw [←oldD]; exact oldSep _ _
      have ec := B.mixed_pair_historical_cross P i d iz u up ab Stage η es XX iSep dSep sp
      have dc := B.history_opposed_cover_ray_cross_exact j P sp H.stage σ X xz jz r rp opp H.mem oldSep newSep
        Stage η es XX (fun t=>τ (χ t)) (strict_steps_compose_sequences τ χ ts hs)
        (fun t=>(clk (χ t)).symm.trans (clock t))
      have jt := XX.orthogonalPositiveCore _ (B.am j) (B.az j) newSep (B.l j) (B.lp j) (B.lz j)
      exact lift _ dc (mix _ ec (fun b=>jt b.succ)) a) (by
        intro kz yz w wp rel
        have gg a : dot (v (B.D (G a))) (v (B.D d))=0 := (dot_comm _ _).trans (dg a)
        have gi a : dot (v (B.D (G a))) (P.cov i).pk.val=0 := by
          have h := congrArg (dot (v (B.D (G a)))) (funext (fun t=>awgn_add_eq_zero_negative _ _ (ab t)))
          have e : (fun t=> -(u*v (B.D d) t)) = (fun t=> (-u)*v (B.D d) t) :=
            funext (fun t=>by grind only)
          rw [e,dot_scale_right_real,gg,AwgnFieldToolkit.mul_zero] at h
          exact h
        have gy a b : dot (v (B.D (G a))) (y b)=0 := by rw [yz];exact AwgnFieldProjection.dot_zero_right _
        rcases B.rank_three_disjoint_triangle_and_mixed_pair_retained_complete k i j ki G Gi d gd kj.symm ji
          P y yl K0 sp (by omega) kz w wp rel gi (fun a=>(dot_comm _ _).trans (jg a)) gy gg iz u up ab with w|w|w
        · exact Or.inl (by simpa only [Nat.add_comm f 2] using w)
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr w))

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
