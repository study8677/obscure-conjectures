import AWGNFourteenthHistoryOneCoverOpposedCoverFamilyGuardLineStage
import AWGNFourteenthHistoryTwoCoversGuardLineFullClosure
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNFourteenthMixedPairHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_head_cover_with_two_covers_guard_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l m₀ : Fin B.q) (ki : k≠i) (li : l≠i) (mi : m₀≠i) (kl : k≠l) (km : k≠m₀) (lm : l≠m₀)
    (g d : Fin B.b) (dg : d≠g) (rank : ((B.k i+B.k k)+B.k l)+B.k m₀=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,(P.cov i).pk.val a+r*v (B.D g) a=0)
    (gd : dot (v (B.D g)) (v (B.D d))=0)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (nextOpp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klp : dot (P.cov k).pk.val (P.cov l).pk.val=0) (kmp : dot (P.cov k).pk.val (P.cov m₀).pk.val=0)
    (kgp : dot (P.cov k).pk.val (v (B.D d))=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) g P iz r rp opp K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) g P iz r rp opp K0 sp y yl
  obtain ⟨M0⟩ := B.low_one_guard_initial_activation i m₀ (Ne.symm mi) g P iz r rp opp K0 sp y yl
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  have da b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have eg a : dot (E a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D d))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gd) a
  let I := twoRetainedOwners l m₀
  have nei a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) li (fun _=>mi) a
  have nek a : I a≠k := Fin.cases (motive:=fun a=>I a≠k) (Ne.symm kl) (fun _=>Ne.symm km) a
  have dis a : ∀ b c,B.A (I a) b≠A c :=
    Fin.cases (motive:=fun a=>∀ b c,B.A (I a) b≠A c) Q.jdis (fun _=>M0.jdis) a
  have ort a : ∀ b c,dot (E b) (v (B.A (I a) c))=0 :=
    Fin.cases (motive:=fun a=>∀ b c,dot (E b) (v (B.A (I a) c))=0) Q.pTail (fun _=>M0.pTail) a
  have cov a : ∀ b,dot (E b) (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>∀ b,dot (E b) (P.cov (I a)).pk.val=0) Q.pJ (fun _=>M0.pJ) a
  obtain ⟨L',τ,ts,time,mg,mi',sep,ei,ew,ey,lift,HK,HG,HT,cross⟩ :=
    B.history_one_cover_opposed_cover_family_guard_line_stage k I nek d P K0 sp y yl
      H.stage H.mem H.inj Kp.jdis dis da H.fdis H.pInd H.pW H.pY
      Kp.pTail ort eg σ ss X xz kz u up nextOpp ky
      Kp.pJ cov (by
        intro z δ ds L0 Y a
        let M := B.activatesOneSites (I z) d
        have apart b c : B.A i b≠M c :=
          Fin.addCases (motive:=fun c=>B.A i b≠M c)
            (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis i (I z) (Ne.symm (nei z)) b c)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d i b)) c
        have gdM c : B.D g≠M c :=
          Fin.addCases (motive:=fun c=>B.D g≠M c)
            (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da g (I z) c)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun e=>dg (B.di e.symm)) c
        exact B.mixed_pair_historical_cross P i g iz r rp opp L0 δ ds Y apart gdM sp a)
  have raw z (b : Fin (B.k z+1)) : dot (P.cov k).pk.val (v (B.A z b))=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
    exact (dot_comm _ _).trans (by simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f k))
  exact B.history_two_covers_guard_line_full_closure l m₀ lm d P K0 sp y yl (by omega)
    L' mg mi' (fun u=>sep _ (H.fdis u) (B.fa u k))
    (fun u=>sep _ (Q.jdis u) (B.dis l k (Ne.symm kl) u))
    (fun u=>sep _ (M0.jdis u) (B.dis m₀ k (Ne.symm km) u))
    (sep _ da (B.da d k)) ei ew ey
    (fun a b=>lift _ (raw l b) (HT 0 · b) a) (fun a b=>lift _ (raw m₀ b) (HT 1 · b) a)
    (lift _ klp (HK 0)) (lift _ kmp (HK 1)) (lift _ kgp HG)
    (fun z hz=>by
      rcases hz with eq|eq
      · subst z
        exact fun R0 δ ds Y φ fs clk=>cross 0 δ ds R0 Y φ fs clk
      · subst z
        exact fun R0 δ ds Y φ fs clk=>cross 1 δ ds R0 Y φ fs clk)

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
