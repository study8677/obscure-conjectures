import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryOneCoverOpposedArbitraryRetained

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_second_history_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l r : Fin B.q) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (ri : r≠i) (rj : r≠j)
    (lk : l≠k) (rk : r≠k) (lr : l≠r)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (rank : ((B.k i+B.k j)+B.k k)+(B.k l+B.k r)=5)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0)
    (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klP : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (krP : dot (P.cov k).pk.val (P.cov r).pk.val=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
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
  let I := twoRetainedOwners l r
  let pick := twoRetainedTailPick B.k l r
  have Ii := twoRetainedOwners_injective lr
  have I0 (a : Fin 2) : I a≠k := Fin.cases (motive:=fun a=>I a≠k) lk (fun _=>rk) a
  have I1 (a : Fin 2) : I a≠i := Fin.cases (motive:=fun a=>I a≠i) li (fun _=>ri) a
  have I2 (a : Fin 2) : I a≠j := Fin.cases (motive:=fun a=>I a≠j) lj (fun _=>rj) a
  have pk (a : Fin 2) : dot (P.cov k).pk.val (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>dot (P.cov k).pk.val (P.cov (I a)).pk.val=0) klP (fun _=>krP) a
  exact B.history_one_cover_opposed_arbitrary_retained_full_span k I Ii I0 pick P K0 sp y yl (by omega)
    Lc mem inj (ac k ki kj) (fun a=>ac (I a) (I1 a) (I2 a)) fa H.pInd H.pW H.pY
    (EqRaw k (Ne.symm ki) (Ne.symm kj)) (fun a=>EqRaw (I a) (Ne.symm (I1 a)) (Ne.symm (I2 a)))
    σ ss X xz kz u up opp pk ky (fun a=>H.pOther a k ki kj)
    (fun a b=>H.pOther b (I a) (I1 a) (I2 a)) (B.two_retained_tail_pick_independent l r lr)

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
