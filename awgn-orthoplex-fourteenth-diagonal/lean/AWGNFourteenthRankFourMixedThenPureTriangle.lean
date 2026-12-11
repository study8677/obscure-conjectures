import AWGNFourteenthHistoryAndDisjointPureTriangleFullSpan
import AWGNFourteenthRankFourMixedPairCoversPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_pure_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (d : Fin B.b) (I : Fin 3→Fin B.q) (Ii : Function.Injective I)
    (ni : ∀ a,I a≠i) (rank : B.k i+((B.k (I 0)+B.k (I 1))+B.k (I 2))=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (opp : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (Iz : ∀ a,(P.cov (I a)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ a,0<c a) (cz : coordinates (fun a=>(P.cov (I a)).pk.val) c=(fun _=>0)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  let stage (a : Fin 3) := Classical.choice
    (B.low_one_guard_initial_activation i (I a) (Ne.symm (ni a)) d P iz u up opp K0 sp y yl)
  let E := B.activatesOneProbes i d
  exact B.history_and_disjoint_pure_triangle_full_span I Ii P K0 sp y yl (by omega)
    H.stage (by omega) H.mem H.inj H.fdis (fun a=>(stage a).jdis) H.pInd H.pW H.pY
    (fun a b u=>(dot_comm _ _).trans ((stage b).pTail a u))
    (fun a b=>(dot_comm _ _).trans ((stage b).pJ a)) σ ss X Iz c cp cz (by
      intro D L δ ds Y a
      let M := entryJoin3 (B.A (I 0)) (B.A (I 1)) (B.A (I 2))
      have sep (Z : CentroidBlock m) (Bz : ∀ a b,Z≠B.A (I a) b) b : Z≠M b := by
        refine Fin.addCases (motive:=fun b=>Z≠M b) ?_ ?_ b
        · intro b
          refine Fin.addCases (motive:=fun b=>Z≠M (Fin.castAdd (B.k (I 2)+1) b)) ?_ ?_ b
          · intro b;simpa only [M,entryJoin3_left] using Bz 0 b
          · intro b;simpa only [M,entryJoin3_middle] using Bz 1 b
        · intro b;simpa only [M,entryJoin3_right] using Bz 2 b
      have ad a : ∀ b,B.A i a≠M b := sep _ (fun j=>B.dis i (I j) (Ne.symm (ni j)) a)
      have dd : ∀ b,B.D d≠M b := sep _ (fun a=>B.da d (I a))
      let τ := fun t=>L.σ (δ t)
      have ts : StrictSteps τ := strict_steps_compose_sequences L.σ δ L.ss ds
      have cancel : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)) :=
        funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
      let S0 := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp _ u up iz cancel).along τ ts
      have dz := Y.noReturnFromSponsor sp (v (B.D d)) S0 ad (Y.polar _ (B.dm d) dd (B.dz d))
      have raw := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) ad (B.l i) (B.lp i) (B.lz i)
      exact Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
        (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using raw a.succ)
        (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dz) a)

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
