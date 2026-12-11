import AWGNFourteenthHistoryAndDisjointGuardTriangleFullSpan
import AWGNFourteenthRankFourPurePairGuardPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_then_disjoint_guard_triangle {m n f h : Nat}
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
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov k).pk.val (P.cov l).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>v (B.D d))))
    (ly : ∀ a,dot (P.cov l).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d)) (y a)=0) :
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
  exact B.history_and_disjoint_guard_triangle_full_span k l kl d P K0 sp y yl (by omega) Lc
    (by omega) mem inj fa (ac k ki kj) (ac l li lj) da H.pInd H.pW H.pY
    (EqRaw k (Ne.symm ki) (Ne.symm kj)) (EqRaw l (Ne.symm li) (Ne.symm lj)) eg
    (fun a=>H.pOther a l li lj) σ ss X kz lz tri ind ly dy (by
      intro L' δ ds Y a
      let M := entryJoin3 (B.A k) (B.A l) (fun _ : Fin 1=>B.D d)
      have sep u (uk : u≠k) (ul : u≠l) a b : B.A u a≠M b := by
        refine Fin.addCases (motive:=fun b=>B.A u a≠M b) ?_ ?_ b
        · intro b
          refine Fin.addCases (motive:=fun b=>B.A u a≠M (Fin.castAdd 1 b)) ?_ ?_ b
          · intro b;simpa only [M,entryJoin3_left] using B.dis u k uk a b
          · intro b;simpa only [M,entryJoin3_middle] using B.dis u l ul a b
        · intro b;simpa only [M,entryJoin3_right] using Ne.symm (B.da d u a)
      exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' δ ds Y i j
        (sep i (Ne.symm ki) (Ne.symm li)) (sep j (Ne.symm kj) (Ne.symm lj)) iz jz r rp opp sp a)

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
