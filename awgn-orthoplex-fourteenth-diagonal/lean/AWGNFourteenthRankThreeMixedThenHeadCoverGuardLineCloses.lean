import AWGNFourteenthHistoricalHeadCoverOneGuardRankSixStage
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNHistoricalCompactSelectedGuardsActivationSeven
import AWGNFourteenthHistoryTwoCoversLineFullClosure
import AWGNFourteenthMixedPairHistoricalCross
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFivePurePairGuardLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_then_head_cover_guard_line_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (g d b : Fin B.b) (dg : d≠g) (bg : b≠g) (bd : b≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+(B.k k+B.k l)=3)
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0)
    (u w : R) (up : 0<u) (wp : 0<w)
    (opp : ∀ a,X.val a+u*(P.cov k).pk.val a+w*v (B.D d) a=0)
    (ind : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D d))))
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*v (B.D g) a=0)
    (gd : dot (v (B.D g)) (v (B.D d))=0) (gb : dot (v (B.D g)) (v (B.D b))=0)
    (klP : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (dlP : dot (v (B.D d)) (P.cov l).pk.val=0)
    (kbP : dot (P.cov k).pk.val (v (B.D b))=0)
    (dbP : dot (v (B.D d)) (v (B.D b))=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) g P iz r rp first K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) g P iz r rp first K0 sp y yl
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  let Lc := H.stage
  let J : Fin 1→Fin B.b := fun _=>d
  let D := fun a=>B.D (J a)
  have sep0 (j : Fin B.b) (jg : j≠g) a : B.D j≠A a := Fin.addCases
    (motive:=fun a=>B.D j≠A a)
    (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da j i a)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>jg (B.di h)) a
  have eg (j : Fin B.b) (gj : dot (v (B.D g)) (v (B.D j))=0) a : dot (E a) (v (B.D j))=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v (B.D j))=0)
      (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ j)
      (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gj) a
  have cancel : X.val=(fun a=> -(u*(P.cov k).pk.val a+coordinates (fun j=>v (D j)) (fun _=>w) a)) := by
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have h:=opp a
    change X.val a= -(u*(P.cov k).pk.val a+w*v (B.D d) a)
    grind only
  obtain ⟨ei,ew,ey,lift,mem,inj,sep,τ,ts,L',time⟩ :=
    B.historical_head_cover_one_guard_rank_six_stage k J (fun _ _ _=>Subsingleton.elim _ _)
      P K0 sp y yl H.stage H.mem H.inj Kp.jdis (fun _=>sep0 d dg) H.pInd H.pW H.pY Kp.pTail
      (fun a _=>eg d gd a) σ ss X xz kz u (fun _=>w) up (fun _=>wp) cancel ind Kp.pJ ky (fun _=>dy)
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let E' := joinVectors (Fin.cases (P.cov k).pk.val (joinVectors E T)) (fun a=>v (D a))
  have cross (L0 : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites l b) (B.activatesOneProbes l b))
      (δ : Nat→Nat) (ds : StrictSteps δ)
      (Y : HistoricalCompactOn L0 P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,L0.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.activatesOneSites l b
    have apart U (ul : ∀ a,U≠B.A l a) (ub : U≠B.D b) c : U≠M c :=
      Fin.addCases (motive:=fun c=>U≠M c)
        (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using ul c)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ub) c
    have pa z (zl : z≠l) a c : B.A z a≠M c :=
      apart _ (B.dis z l zl a) (Ne.symm (B.da b z a)) c
    have ga := apart _ (B.da g l) (fun e=>bg (B.di e.symm))
    have da := apart _ (B.da d l) (fun e=>bd (B.di e.symm))
    have old a c : A a≠M c := Fin.addCases (motive:=fun a=>A a≠M c)
      (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using pa i (Ne.symm li) a c)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using ga c) a
    have ye := B.mixed_pair_historical_cross P i g iz r rp first L0 δ ds Y
      (pa i (Ne.symm li)) ga sp
    let ξ := fun t=>τ (φ t)
    have xs := strict_steps_compose_sequences τ φ ts fs
    let clock0 := fun t=>Lc.σ (σ t)
    have clock : (fun t=>clock0 (ξ t))=(fun t=>L0.σ (δ t)) := by
      funext t
      exact ((clk t).trans (time (φ t))).symm
    let raw := fun t=>coordinates (fun a=>Z (clock0 t) (A a)) (Lc.θ (σ t))
    let val := fun t=>orthogonalResidual (fun j=>P.W (clock0 t) (X.block.p j)) (X.block.hp t) (raw t)
    let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>val t) 0
    let rg (a : Fin (n+7)) := -X.val a
    have cancel : X.val=(fun a=> -((1:R)*rg a)) := by
      exact funext (fun a=>by dsimp [rg];grind only)
    let S0 := HistoricalGuardSponsor.ofPreparedRay X.block H.mem (fun t u=>le_of_lt (Lc.tp (σ t) u))
      (fun t=>Lc.tm (σ t)) wt (fun _=>le_of_lt (compact_weight_positive _ _)) (xz ▸ X.limW)
      rg 1 (by grind only) X.val cancel X.limV
    let Packet (seq : Nat→Nat) := ∃ S : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t))
      P.o (fun D=>D∈base) (fun t=>s (seq t)) K P.S rg,∀ a b,S.atoms a≠M b
    have old0 : Packet (fun t=>clock0 (ξ t)) := ⟨S0.along ξ xs,old⟩
    obtain ⟨S',sdis⟩ : Packet (fun t=>L0.σ (δ t)) := clock ▸ old0
    have p0 : dot X.val Y.val≤0 := by
      exact Y.polarOfDisjointCompactSponsor sp X.val S' sdis
    have pp : dot (P.cov k).pk.val Y.val≤0 := by
      let p := (P.cov k).pk
      have same : p.val=(fun j=> -((1:R)*(-p.val j))) := by funext j;grind only
      let θ := fun t=>L0.σ (δ t)
      have hs := strict_steps_compose_sequences L0.σ δ L0.ss ds
      let sponsor := (HistoricalGuardSponsor.ofCover p (B.am k) sp
        (fun j=> -p.val j) (1:R) (by grind only) kz same).along θ hs
      exact Y.polarOfDisjointCompactSponsor sp p.val sponsor (pa k kl)
    have gp : dot (v (B.D d)) Y.val≤0 := Y.polar _ (B.dm d) da (B.dz d)
    let Zc : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D d)))
    let c : Fin 3→R := Fin.cases 1 (Fin.cases u (fun _ : Fin 1=>w))
    have cp : ∀ b,0<c b := Fin.cases (motive:=fun b=>0<c b) (by change (0:R)<1;grind only)
      (Fin.cases (motive:=fun b=>0<c b.succ) up (fun _=>wp))
    have cz : coordinates Zc c=(fun _=>0) := by
      funext a
      rw [awgn_coordinates_three]
      have h:=opp a
      change 1*X.val a+u*(P.cov k).pk.val a+w*v (B.D d) a=0
      grind only
    have zpol := positive_dependency_polar_is_orthogonal Zc c cp cz Y.val
      (Fin.cases (motive:=fun b=>dot (Zc b) Y.val≤0) p0
        (Fin.cases (motive:=fun b=>dot (Zc b.succ) Y.val≤0) pp (fun _=>gp)))
    exact lift _ (zpol 1) ye
      (fun a=>Y.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) (pa k kl) (B.l k) (B.lp k) (B.lz k) a.succ)
      (fun _=>zpol 2) a
  have core j u a : dot (v (B.A j u)) (P.cov a).pk.val=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨j,u⟩) id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
    simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f a)
  exact B.history_one_cover_guard_line_closes_with_lineage l i li b P K0 sp y yl (by omega)
    L' mem inj (fun a=>sep _ (H.fdis a) (B.fa a k) (fun _=>Ne.symm (B.df d a)))
    (fun a=>sep _ (Q.jdis a) (B.dis l k (Ne.symm kl) a) (fun _=>Ne.symm (B.da d l a)))
    (sep _ (sep0 b bg) (B.da b k) (fun _ e=>bd (B.di e))) ei ew ey
    (fun a j=>lift _ ((dot_comm _ _).trans (core l j k)) (fun a=>Q.pTail a j)
      (fun a=>B.ao k l kl a.succ j) (fun _=>(dot_comm _ _).trans (B.ed l j d)) a)
    (lift _ klP Q.pJ (fun a=>core k a.succ l) (fun _=>dlP))
    (lift _ kbP (eg b gb) (fun a=>B.ed k a.succ b) (fun _=>dbP)) cross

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
