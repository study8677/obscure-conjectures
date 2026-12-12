import AWGNFourteenthHistoryOneCoverOpposedCoverGuardLineStage
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNFourteenthRankFourPurePairGuardPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_then_head_cover_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (kl : k≠l)
    (d : Fin B.b) (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (nextOpp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klp : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (kgp : dot (P.cov k).pk.val (v (B.D d))=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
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
  have ac z (zi : z≠i) (zj : z≠j) a b : B.A z a≠Ac b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi _ a)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj _ a) (Fin.cast ar.symm b)
  have da b : B.D d≠Ac b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm b)
  have fa a b : B.F a≠Ac b := H.fdis a _
  have core z b : dot (v (B.A z b)) (P.cov j).pk.val=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
    simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f j)
  have EqRaw z (iz : i≠z) (jz : j≠z) a b : dot (E a) (v (B.A z b))=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0)
      ((dot_comm _ _).trans (core z b)) ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z iz a.succ b)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z jz a.succ b) a
  have eg a : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) qg
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  obtain ⟨L',τ,ts,time,mg,mi,sep,ei,ew,ey,lift,HK,HG,HT,cross⟩ :=
    B.history_one_cover_opposed_cover_guard_line_stage k l (Ne.symm kl) d P K0 sp y yl (by omega)
      Lc mem inj (ac k ki kj) (ac l li lj) da fa H.pInd H.pW H.pY
      (EqRaw k (Ne.symm ki) (Ne.symm kj)) (EqRaw l (Ne.symm li) (Ne.symm lj)) eg
      σ ss X xz kz u up nextOpp klp kgp ky
      (fun a=>H.pOther a k ki kj) (fun a=>H.pOther a l li lj) (by
        intro δ ds L0 Y a
        let M := B.activatesOneSites l d
        have apart z (zl : z≠l) b c : B.A z b≠M c :=
          Fin.addCases (motive:=fun c=>B.A z b≠M c)
            (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z l zl b c)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d z b)) c
        exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L0 δ ds Y i j
          (apart i (Ne.symm li)) (apart j (Ne.symm lj)) iz jz r rp opp sp a)
  have raw b : dot (P.cov k).pk.val (v (B.A l b))=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨l,b⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
    exact (dot_comm _ _).trans (by simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f k))
  exact B.history_one_cover_guard_line_closes_with_lineage l k (Ne.symm kl) d P K0 sp y yl (by omega)
    L' mg mi (fun u=>sep _ (fa u) (B.fa u k)) (fun u=>sep _ (ac l li lj u) (B.dis l k (Ne.symm kl) u))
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
