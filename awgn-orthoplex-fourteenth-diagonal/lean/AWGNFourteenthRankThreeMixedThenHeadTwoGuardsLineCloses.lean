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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_then_head_two_guards_line_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (g : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+(B.k k+B.k l)=3)
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (u : Fin 2→R) (up : ∀ a,0<u a)
    (opp : X.val=(fun a=> -(coordinates (fun c=>v (B.D (G c))) u a)))
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*v (B.D g) a=0)
    (gg : ∀ c,dot (v (B.D g)) (v (B.D (G c)))=0)
    (gk : ∀ c,dot (v (B.D (G c))) (P.cov k).pk.val=0)
    (gl : ∀ c,dot (v (B.D (G c))) (P.cov l).pk.val=0)
    (gy : ∀ c a,dot (v (B.D (G c))) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) g P iz r rp first K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) g P iz r rp first K0 sp y yl
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  let Lc := H.stage
  let D (c : Fin 2) := B.D (G c)
  let V (c : Fin 2) := v (D c)
  have mem := H.mem
  have inj := H.inj
  have da c b : D c≠A b := Fin.addCases (motive:=fun b=>D c≠A b)
    (fun b=>by simpa only [A,D,activatesOneSites,Fin.addCases_left] using B.da (G c) i b)
    (fun _=>by simpa only [A,D,activatesOneSites,Fin.addCases_right] using fun h=>gd c (B.di h)) b
  have eg a c : dot (E a) (V c)=0 := Fin.addCases (motive:=fun a=>dot (E a) (V c)=0)
    (fun a=>by simpa only [E,D,V,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (G c))
    (fun _=>by simpa only [E,D,V,activatesOneProbes,joinVectors,Fin.addCases_right] using gg c) a
  have di : CoordinateIndependent V := independent_injective_owner_subframe _ B.dd G Gi
  have Di : Function.Injective D := fun _ _ eq=>Gi (B.di eq)
  obtain ⟨J,L',time⟩ := X.activateSelectedGuardsSeven ss P.WL K0 sp mem inj H.pInd H.pW
    D (fun c=>B.dm (G c)) da (fun c=>B.dz (G c)) di Di eg u up xz opp P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  let E' := joinVectors E V
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',Fin.addCases_left] using mem a)
    (fun a=>by simpa only [A',Fin.addCases_right,D] using B.dm (G a)) a
  have i' : Function.Injective A' := fin_join_injective_disjoint A D inj Di (fun a c=>Ne.symm (da c a))
  have sep U (old : ∀ a,U≠A a) (ud : ∀ c,U≠D c) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',Fin.addCases_left] using old b)
      (fun c=>by simpa only [A',Fin.addCases_right] using ud c) b
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD c a : dot (P.W0 a) (V c)=0 := geom.2.1 _ (B.dm (G c)) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (G c))) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : ∀ c,dot (V c) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun c=>by simpa only [E',joinVectors,Fin.addCases_right] using g c) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E V H.pInd di eg
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun c=>(dot_comm _ _).trans (WD c a)) b)
  have cross (δ : Nat→Nat) (ds : StrictSteps δ)
      (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites k l) (B.opposedProbes k l (P.cov l).pk.val))
      (Y : HistoricalCompactOn R' P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,R'.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.opposedSites k l
    have apart U (uk : ∀ a,U≠B.A k a) (ul : ∀ a,U≠B.A l a) b : U≠M b :=
      Fin.addCases (motive:=fun b=>U≠M b)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using uk a)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using ul a) b
    have pa z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
      apart _ (B.dis z k zk a) (B.dis z l zl a) b
    have old a b : A a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
      (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using pa i (Ne.symm ki) (Ne.symm li) a b)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using apart _ (B.da g k) (B.da g l) b) a
    have ye := B.mixed_pair_historical_cross P i g iz r rp first R' δ ds Y
      (pa i (Ne.symm ki) (Ne.symm li)) (apart _ (B.da g k) (B.da g l)) sp
    let ξ := fun t=>φ t+J
    have xs : StrictSteps ξ := fun t=>Nat.add_lt_add_right (fs t) J
    have clock : (fun t=>τ (ξ t))=(fun t=>R'.σ (δ t)) := by
      funext t
      exact (clk t).trans (time (φ t)) |>.symm
    let raw := fun t=>coordinates (fun a=>Z (τ t) (A a)) (Lc.θ (σ t))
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
      Y.polar _ (B.dm (G c)) (apart _ (B.da (G c) k) (B.da (G c) l)) (B.dz (G c))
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
  exact B.history_two_covers_line_full_closure k l kl P K0 sp y yl (by omega) L' m' i'
    (fun u=>sep _ (Kp.jdis u) (fun c=>Ne.symm (B.da (G c) k u)))
    (fun u=>sep _ (Q.jdis u) (fun c=>Ne.symm (B.da (G c) l u)))
    (fun a=>sep _ (H.fdis a) (fun c=>Ne.symm (B.df (G c) a))) wi ww (fun a b=>mix _ (H.pY · b) (fun c=>gy c b) a)
    (fun a b=>mix _ (fun a=>Kp.pTail a b) (fun c=>(dot_comm _ _).trans (B.ed k b (G c))) a)
    (fun a b=>mix _ (fun a=>Q.pTail a b) (fun c=>(dot_comm _ _).trans (B.ed l b (G c))) a)
    (mix _ Kp.pJ gk) (mix _ Q.pJ gl) cross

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
