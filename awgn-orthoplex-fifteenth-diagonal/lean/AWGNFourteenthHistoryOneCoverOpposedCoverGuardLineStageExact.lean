import AWGNFourteenthHistoryOneCoverGuardLineCloses
import AWGNPreparedGuardSponsorRay
import AWGNHistoryRetainedOpposedCalibratedStageExactSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_one_cover_opposed_cover_guard_line_stage_exact {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (j k : Fin B.q) (kj : k≠j) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (_rank : (e+B.k j)+B.k k=5)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (_kd : ∀ u a,B.A k u≠A a) (_gd : ∀ a,B.D d≠A a)
    (_fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (E a) (v (B.A k u))=0) (gE : ∀ a,dot (E a) (v (B.D d))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ u,X.val u+r*(P.cov j).pk.val u=0)
    (_jkP : dot (P.cov j).pk.val (P.cov k).pk.val=0) (_jgP : dot (P.cov j).pk.val (v (B.D d))=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (Ej : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (Ek : ∀ a,dot (E a) (P.cov k).pk.val=0)
    (oldCross : ∀ δ : Nat→Nat,∀ _ds : StrictSteps δ,
      ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k d) (B.activatesOneProbes k d),
      ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (σ (χ t))=R'.σ (δ t))→∀ a,dot (E a) Y.val=0) :
    let D0 : Fin 0→CentroidBlock m := fun a=>Fin.elim0 a
    let M := entryJoin3 A (B.A j) D0
    let H := joinVectors E (fun a : Fin (B.k j)=>v (B.A j a.succ))
    let E' := joinVectors (Fin.cases (P.cov j).pk.val H) (fun a=>v (D0 a))
    ∃ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M E',
      ∃ τ : Nat→Nat,StrictSteps τ ∧ (∀ t,L'.σ t=L.σ (σ (τ t))) ∧
      (∀ a,M a∈base) ∧ Function.Injective M ∧
      (∀ z : CentroidBlock m,(∀ a,z≠A a)→(∀ a,z≠B.A j a)→∀ a,z≠M a) ∧
      CoordinateIndependent E' ∧ (∀ a b,dot (P.W0 a) (E' b)=0) ∧ (∀ a b,dot (E' a) (y b)=0) ∧
      (∀ z : Fin (n+7)→R,dot (P.cov j).pk.val z=0→(∀ i,dot (H i) z=0)→∀ i,dot (E' i) z=0) ∧
      (∀ b,dot (H b) (P.cov k).pk.val=0) ∧ (∀ b,dot (H b) (v (B.D d))=0) ∧
      (∀ a b,dot (H a) (v (B.A k b))=0) ∧
      (∀ δ : Nat→Nat,∀ _ds : StrictSteps δ,
        ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites k d) (B.activatesOneProbes k d),
        ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
        ∀ t : Nat→Nat,StrictSteps t → (∀ a,R'.σ (δ a)=L'.σ (t a)) → ∀ a,dot (E' a) Y.val=0) := by
  intro D0 M0 H0 E0
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let H := joinVectors E T
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _
    ei (B.tail_independent j) (fun a b=>jE a b.succ)
  let G (z : Fin B.q) (a : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,a⟩) id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z a).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z a).2.1 0 (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have HW a b : dot (P.W0 a) (H b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right,T] using w _ (B.am j b.succ) a) b
  have glue (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (H a) x=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) x=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using ex b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using tx b) a
  have HJ b : dot (H b) (P.cov j).pk.val=0 := glue _ Ej (fun a=>MC j a.succ j) b
  have HK b : dot (H b) (P.cov k).pk.val=0 := glue _ Ek (fun a=>MC j a.succ k) b
  have HG b : dot (H b) (v (B.D d))=0 := glue _ gE (fun a=>B.ed j a.succ d) b
  have HY a b : dot (H a) (y b)=0 := glue _ (ey · b) (fun a=>MY j a.succ b) a
  have HT a b : dot (H a) (v (B.A k b))=0 :=
    glue _ (fun a=>kE a b) (fun a=>B.ao j k (Ne.symm kj) a.succ b) a
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun u t=>P.iv _ (B.am j u) t)
  have cancel : X.val=(fun u=> -(r*(P.cov j).pk.val u)) := by
    funext u
    have eq:=opp u
    grind only
  obtain ⟨ji,jw,jy,ext,mg,mi,sep,τ,ts,L',time⟩ :=
    history_retained_opposed_calibrated_stage_exact_seven L σ ss X (P.cov j).pk rates Fin.succ
      (fun _=>rfl) ag (B.am j) ai (B.ai j) (fun u d=>Ne.symm (jd d u)) 0 0 K0 sp P.WL P.iw P.iv
      r rp xz jz cancel HI HW HJ y jy HY
  let E' := joinVectors (Fin.cases (P.cov j).pk.val H) (fun a : Fin 0=>v (Fin.elim0 a))
  have cross (δ : Nat→Nat) (ds : StrictSteps δ)
      (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k d) (B.activatesOneProbes k d))
      (Y : HistoricalCompactOn R' P.W0 ω v δ)
      (t : Nat→Nat) (tt : StrictSteps t) (te : ∀ a,R'.σ (δ a)=L'.σ (t a)) a : dot (E' a) Y.val=0 := by
    let M := B.activatesOneSites k d
    have oldSep b a : A b≠M a := Fin.addCases (motive:=fun a=>A b≠M a)
      (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using Ne.symm (_kd a b))
      (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (_gd b)) a
    have newSep b a : B.A j b≠M a := Fin.addCases (motive:=fun a=>B.A j b≠M a)
      (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis j k (Ne.symm kj) b a)
      (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d j b)) a
    let χ := fun t=>L.σ (σ t)
    let ξ := fun z=>τ (t z)
    have xs : StrictSteps ξ := strict_steps_compose_sequences τ t ts tt
    have clk : (fun a=>χ (ξ a))=(fun a=>R'.σ (δ a)) := by
      funext a
      exact ((te a).trans (time (t a))).symm
    let raw := fun t=>coordinates (fun i=>Z (χ t) (A i)) (L.θ (σ t))
    let rv := fun t=>orthogonalResidual (fun i=>P.W (χ t) (X.block.p i)) (X.block.hp t) (raw t)
    let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>rv t) 0
    let sponsor := HistoricalGuardSponsor.ofPreparedRay X.block ag (fun t i=>AwgnFieldToolkit.le_of_lt (L.tp (σ t) i))
      (fun t=>L.tm (σ t)) wt (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (xz ▸ X.limW) (P.cov j).pk.val r rp X.val cancel X.limV
    let Statement (seq : Nat→Nat) := ∃ s0 : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t)) P.o
        (fun D=>D∈base) (fun t=>s (seq t)) K P.S (P.cov j).pk.val,
        ∀ a b,s0.atoms a≠M b
    have pos0 : Statement (fun t=>χ (ξ t)) := ⟨sponsor.along ξ xs,oldSep⟩
    have pos : Statement (fun a=>R'.σ (δ a)) := clk ▸ pos0
    obtain ⟨pS,psep⟩ := pos
    let η := fun t=>R'.σ (δ t)
    have es := strict_steps_compose_sequences R'.σ δ R'.ss ds
    have rad : (P.cov j).pk.val=(fun a=> -(1* -(P.cov j).pk.val a)) := by funext a;grind only
    let neg := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp
      (fun a=> -(P.cov j).pk.val a) 1 (by grind only) jz rad).along η es
    have ray := Y.noReturnFromOpposedSponsors sp _ pS neg psep newSep
    have tail b := Y.orthogonalPositiveCore _ (B.am j) (B.az j) newSep (B.l j) (B.lp j) (B.lz j) b
    exact ext Y.val ray (glue _ (oldCross δ ds R' Y ξ xs (congrFun clk)) (fun b=>tail b.succ)) a
  exact ⟨L',τ,ts,time,mg,mi,sep,ji,jw,jy,ext,HK,HG,HT,cross⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
