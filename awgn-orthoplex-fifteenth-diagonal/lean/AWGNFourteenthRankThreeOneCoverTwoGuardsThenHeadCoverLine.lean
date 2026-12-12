import AWGNFourteenthHistoryOneCoverOpposedCoverGuardLineStage
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNFourteenthSelectedGuardsHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_one_cover_two_guards_then_head_cover_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (d : Fin B.b) (dg : ∀ g,G g≠d) (rank : B.k i+(B.k k+B.k l)=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowSomeGuardsInitialActivationSevenResidual B i j₀ G P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : Fin 2→R) (rp : ∀ a,0<r a)
    (opp : (P.cov i).pk.val=(fun a=> -(AwgnFieldProjection.coordinates (fun t=>v (B.D (G t))) r a)))
    (gd : ∀ a,dot (v (B.D (G a))) (v (B.D d))=0)
    (Gk : ∀ a,dot (v (B.D (G a))) (P.cov k).pk.val=0)
    (Gl : ∀ a,dot (v (B.D (G a))) (P.cov l).pk.val=0)
    (Gy : ∀ a b,dot (v (B.D (G a))) (y b)=0)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (nextOpp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klp : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (kgp : dot (P.cov k).pk.val (v (B.D d))=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨Kp⟩ := B.low_some_guards_initial_activation i k (Ne.symm ki) G Gi P iz r rp opp Gk K0 sp y yl Gy
  obtain ⟨Q⟩ := B.low_some_guards_initial_activation i l (Ne.symm li) G Gi P iz r rp opp Gl K0 sp y yl Gy
  have da := H.ddis d dg
  have eg a : dot (B.activatesSomeProbes i G a) (v (B.D d))=0 := H.pD d dg a gd
  obtain ⟨L',τ,ts,time,mg,mi,sep,ei,ew,ey,lift,HK,HG,HT,cross⟩ :=
    B.history_one_cover_opposed_cover_guard_line_stage k l (Ne.symm kl) d P K0 sp y yl (by omega)
      H.stage H.mem H.inj Kp.jdis Q.jdis da H.fdis H.pInd H.pW H.pY
      Kp.pTail Q.pTail eg σ ss X xz kz u up nextOpp klp kgp ky
      Kp.pJ Q.pJ (by
        intro δ ds L0 Y a
        let M := B.activatesOneSites l d
        have apart b c : B.A i b≠M c :=
          Fin.addCases (motive:=fun c=>B.A i b≠M c)
            (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis i l (Ne.symm li) b c)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d i b)) c
        have gdM g c : B.D (G g)≠M c :=
          Fin.addCases (motive:=fun c=>B.D (G g)≠M c)
            (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da (G g) l c)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun e=>dg g (B.di e)) c
        exact B.selected_guards_historical_cross i G P iz r rp opp L0 δ ds Y apart gdM sp a)
  have raw b : dot (P.cov k).pk.val (v (B.A l b))=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨l,b⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
    exact (dot_comm _ _).trans (by simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f k))
  exact B.history_one_cover_guard_line_closes_with_lineage l k (Ne.symm kl) d P K0 sp y yl (by omega)
    L' mg mi (fun u=>sep _ (H.fdis u) (B.fa u k)) (fun u=>sep _ (Q.jdis u) (B.dis l k (Ne.symm kl) u))
    (sep _ da (B.da d k)) ei ew ey (fun a b=>lift _ (raw b) (HT · b) a)
    (lift _ klp HK) (lift _ kgp HG)
    (fun R0 δ ds Y φ fs clk=>cross δ ds R0 Y φ fs clk)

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
