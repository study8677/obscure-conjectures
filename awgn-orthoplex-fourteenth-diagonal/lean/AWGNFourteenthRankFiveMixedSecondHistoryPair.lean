import AWGNFourteenthRankFiveMixedPairCoversLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryOneCoverOpposedArbitraryRetained

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_mixed_second_history_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l r : Fin B.q) (ki : k≠i) (li : l≠i) (ri : r≠i)
    (lk : l≠k) (rk : r≠k) (lr : l≠r)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (rank : (B.k i+B.k k)+(B.k l+B.k r)=5)
    (d : Fin B.b) (iz : (P.cov i).pk.weight=0) (ρ : R) (ρp : 0<ρ)
    (first : ∀ u,(P.cov i).pk.val u+ρ*v (B.D d) u=0)
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0)
    (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klP : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (krP : dot (P.cov k).pk.val (P.cov r).pk.val=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  let stage (z : Fin B.q) (zi : z≠i) := Classical.choice
    (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz ρ ρp first K0 sp y yl)
  let I := twoRetainedOwners l r
  let pick := twoRetainedTailPick B.k l r
  have Ii := twoRetainedOwners_injective lr
  have I0 (a : Fin 2) : I a≠k := Fin.cases (motive:=fun a=>I a≠k) lk (fun _=>rk) a
  have I1 (a : Fin 2) : I a≠i := Fin.cases (motive:=fun a=>I a≠i) li (fun _=>ri) a
  have pk (a : Fin 2) : dot (P.cov k).pk.val (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>dot (P.cov k).pk.val (P.cov (I a)).pk.val=0) klP (fun _=>krP) a
  exact B.history_one_cover_opposed_arbitrary_retained_full_span k I Ii I0 pick P K0 sp y yl (by omega)
    H.stage H.mem H.inj (stage k ki).jdis (fun a=>(stage (I a) (I1 a)).jdis) H.fdis H.pInd H.pW H.pY
    (stage k ki).pTail (fun a=>(stage (I a) (I1 a)).pTail)
    σ ss X xz kz u up opp pk ky (stage k ki).pJ
    (fun a=>(stage (I a) (I1 a)).pJ) (B.two_retained_tail_pick_independent l r lr)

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
