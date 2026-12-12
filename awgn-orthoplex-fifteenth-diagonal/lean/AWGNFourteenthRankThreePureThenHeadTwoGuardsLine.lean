import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNPreparedGuardSponsorRay
import AWGNHistoricalCompactSelectedGuardsActivationSeven
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthSelectedGuardsHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_pure_then_head_two_guards_with_cover_guard_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ki : k≠i) (kj : k≠j) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (g : Fin B.b) (gd : ∀ a,G a≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+B.k k=3)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (u : Fin 2→R) (up : ∀ a,0<u a)
    (opp : X.val=(fun a=> -(coordinates (fun j=>v (B.D (G j))) u a)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (qg : ∀ z,dot (P.cov j).pk.val (v (B.D z))=0)
    (gk : ∀ a,dot (v (B.D (G a))) (P.cov k).pk.val=0)
    (gg : ∀ a,dot (v (B.D (G a))) (v (B.D g))=0)
    (gy : ∀ a b,dot (v (B.D (G a))) (y b)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  let D (c : Fin 2) := B.D (G c)
  let V (c : Fin 2) := v (D c)
  have da c a : D c≠Ac a := Fin.addCases (motive:=fun a=>D c≠A a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_left] using B.da (G c) i a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_right] using B.da (G c) j a) (Fin.cast ar.symm a)
  have eg (d' : Fin B.b) a : dot (E a) (v (B.D d'))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d'))=0) (qg d')
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d'))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d')
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d') a) a
  have di : CoordinateIndependent V := independent_injective_owner_subframe _ B.dd G Gi
  have Di : Function.Injective D := fun _ _ eq=>Gi (B.di eq)
  obtain ⟨J,L',time⟩ := X.activateSelectedGuardsSeven ss P.WL K0 sp mem inj H.pInd H.pW
    D (fun c=>B.dm (G c)) da (fun c=>B.dz (G c)) di Di (fun a c=>eg (G c) a)
    u up xz opp P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let E' := joinVectors E V
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) Ac D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',Fin.addCases_left] using mem a)
    (fun a=>by simpa only [A',Fin.addCases_right,D] using B.dm (G a)) a
  have i' : Function.Injective A' := fin_join_injective_disjoint Ac D inj Di (fun a c=>Ne.symm (da c a))
  have sep U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) (ud : ∀ c,U≠D c) b : U≠A' b := by
    refine Fin.addCases (motive:=fun b=>U≠A' b) ?_ ?_ b
    · intro b
      rw [show A' (Fin.castAdd 2 b)=A (Fin.cast ar.symm b) by simp only [A',Fin.addCases_left,Ac]]
      exact Fin.addCases (motive:=fun b=>U≠A b)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using ui a)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using uj a) (Fin.cast ar.symm b)
    · intro b
      simpa only [A',Fin.addCases_right] using ud b
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b a : dot (v (B.A z b)) (P.cov a).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z b).2.1 0 (Fin.castAdd f a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD c a : dot (P.W0 a) (V c)=0 := geom.2.1 _ (B.dm (G c)) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (G c))) a
  have eRaw z (zi : z≠i) (zj : z≠j) a b : dot (E a) (v (B.A z b))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0) ((dot_comm _ _).trans (tp z b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z (Ne.symm zi) a.succ b)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z (Ne.symm zj) a.succ b) a) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : ∀ a,dot (V a) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun b=>by simpa only [E',joinVectors,Fin.addCases_right] using g b) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E V H.pInd di (fun a b=>eg (G b) a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun c=>(dot_comm _ _).trans (WD c a)) b)
  have cross (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k g) (B.activatesOneProbes k g))
      (δ : Nat→Nat) (ds : StrictSteps δ)
      (Y : HistoricalCompactOn R' P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,R'.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.activatesOneSites k g
    have apart U (uk : ∀ a,U≠B.A k a) (ug : U≠B.D g) b : U≠M b :=
      Fin.addCases (motive:=fun b=>U≠M b)
        (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk a)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ug) b
    have pa z (zk : z≠k) a b : B.A z a≠M b :=
      apart _ (B.dis z k zk a) (Ne.symm (B.da g z a)) b
    have old a b : Ac a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using pa i (Ne.symm ki) a b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using pa j (Ne.symm kj) a b)
      (Fin.cast ar.symm a)
    have ye := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P R' δ ds Y i j
      (pa i (Ne.symm ki)) (pa j (Ne.symm kj)) iz jz r rp first sp
    let ξ := fun t=>φ t+J
    have xs : StrictSteps ξ := fun t=>Nat.add_lt_add_right (fs t) J
    have clock : (fun t=>τ (ξ t))=(fun t=>R'.σ (δ t)) := by
      funext t
      exact (clk t).trans (time (φ t)) |>.symm
    let raw := fun t=>coordinates (fun a=>Z (τ t) (Ac a)) (Lc.θ (σ t))
    let val := fun t=>orthogonalResidual (fun j=>P.W (τ t) (X.block.p j)) (X.block.hp t) (raw t)
    let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>val t) 0
    let rg (a : Fin (n+7)) := -X.val a
    have cancel : X.val=(fun a=> -((1:R)*rg a)) := by
      exact funext (fun a=>by dsimp [rg];grind only)
    let S0 := HistoricalGuardSponsor.ofPreparedRay X.block mem (fun t u=>le_of_lt (Lc.tp (σ t) u))
      (fun t=>Lc.tm (σ t)) wt (fun _=>le_of_lt (compact_weight_positive _ _)) (xz ▸ X.limW)
      rg 1 (by grind only) X.val cancel X.limV
    let Packet (seq : Nat→Nat) := ∃ S : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t))
      P.o (fun D=>D∈base) (fun t=>s (seq t)) K P.S rg,∀ a b,S.atoms a≠M b
    have old0 : Packet (fun t=>τ (ξ t)) := ⟨S0.along ξ xs,old⟩
    obtain ⟨S',sdis⟩ : Packet (fun t=>R'.σ (δ t)) := clock ▸ old0
    have p0 : dot X.val Y.val≤0 := by
      exact Y.polarOfDisjointCompactSponsor sp X.val S' sdis
    have gp c : dot (V c) Y.val≤0 :=
      Y.polar _ (B.dm (G c)) (apart _ (B.da (G c) k) (fun e=>gd c (B.di e))) (B.dz (G c))
    let Zc : Fin 3→Fin (n+7)→R := Fin.cases X.val V
    let c : Fin 3→R := Fin.cases 1 u
    have cp b : 0<c b := Fin.cases (motive:=fun b=>0<c b) (by change (0:R)<1;grind only) up b
    have cz : coordinates Zc c=(fun _=>0) := by
      funext a
      simp only [Zc,c,coordinates,AwgnFieldProjection.finSum_succ (n:=2),Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
      have p := congrFun opp a
      change X.val a= -(AwgnFieldProjection.finSum (fun b=>u b*V b a)) at p
      grind only
    have yng c' : dot (V c') Y.val=0 := positive_dependency_polar_is_orthogonal Zc c cp cz Y.val
      (fun b=>Fin.cases (motive:=fun b=>dot (Zc b) Y.val≤0) p0 gp b) c'.succ
    exact mix Y.val ye yng a
  exact B.history_one_cover_guard_line_closes_with_lineage k i ki g P K0 sp y yl (by omega)
    L' m' i' (fun a=>sep _ (B.fa a i) (B.fa a j) (fun c=>Ne.symm (B.df (G c) a)))
    (fun u=>sep _ (B.dis k i ki u) (B.dis k j kj u) (fun c=>Ne.symm (B.da (G c) k u)))
    (sep _ (B.da g i) (B.da g j) (fun c h=>gd c (B.di h.symm)))
    wi ww (fun a b=>mix _ (H.pY · b) (gy · b) a)
    (fun a b=>mix _ (fun a=>eRaw k ki kj a b) (fun c=>(dot_comm _ _).trans (B.ed k b (G c))) a)
    (mix _ (fun a=>H.pOther a k ki kj) gk) (mix _ (eg g) gg) cross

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
