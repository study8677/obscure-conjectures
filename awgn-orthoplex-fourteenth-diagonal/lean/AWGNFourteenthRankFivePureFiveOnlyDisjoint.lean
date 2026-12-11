import AWGNFourteenthRankFivePureFiveRoute
import AWGNFourteenthSecondHistoryPairRouting

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_five_only_disjoint {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=5) (hb : B.b=0) (hh : h=10)
    (one : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (second : ∀ (i j : Fin B.q) (_ij : i≠j) (u : R),
      (P.cov i).pk.weight=0 → (P.cov j).pk.weight=0 → 0<u →
      (∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) →
      ∀ (J : Fin 3→Fin B.q), Function.Injective J → (∀ a,J a≠i) → (∀ a,J a≠j) →
      ∀ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
      ∀ σ : Nat→Nat,AwgnBisection.StrictSteps σ →
        ∀ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
          (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
        let d := (Fin.cases X.val (fun k=>(P.cov (J k)).pk.val) : Fin 4→Fin (n+7)→R)
        let e := (Fin.cases X.weight (fun k=>(P.cov (J k)).pk.weight) : Fin 4→R)
        ∀ l r : Fin 4,l≠r → l≠0 → r≠0 → e l=0 → e r=0 → ∀ t : R,0<t → (∀ a,d l a+t*d r a=0) →
          (∀ a,a≠l→a≠r→dot (d l) (d a)=0 ∧ dot (d r) (d a)=0) →
          (∀ a,dot (d l) (y a)=0 ∧ dot (d r) (y a)=0) →
          Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f))) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  apply B.rank_five_pure_five_route hq hb hh one P K0 sp y yl
  intro i j ij u iz jz up first J Ji hi hj H σ ss X d e l r lr lz rz t tp rel ext dest
  by_cases hl : l=0
  · exact B.second_history_pair_route i j one J Ji hi hj P y yl K0 sp H σ ss X l r lr
      (Or.inl hl) lz rz t tp rel ext dest
  by_cases hr : r=0
  · exact B.second_history_pair_route i j one J Ji hi hj P y yl K0 sp H σ ss X l r lr
      (Or.inr hr) lz rz t tp rel ext dest
  exact second i j ij u iz jz up first J Ji hi hj H σ ss X l r lr hl hr lz rz t tp rel ext dest

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
