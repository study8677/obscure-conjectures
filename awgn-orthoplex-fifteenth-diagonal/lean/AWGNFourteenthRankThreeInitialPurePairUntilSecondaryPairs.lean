import AWGNFourteenthRankThreeInitialPurePairUntilShortSecondary
import AWGNFourteenthRankThreePurePairSecondaryTriangle
import AWGNFourteenthRankThreeInitialPurePairThreeSpace
import AWGNFourteenthRankThreeInitialPurePairMaximalSecondary
import AWGNFourteenthHistoryCoversThreeSpaceWithSelectedGuards
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_until_secondary_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (hb : B.b=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness (2+B.b) (fun D=>D∈base) Z B.F (2+(B.b+f)-3)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
          (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
        let p := (Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val) : Fin 2→Fin (n+7)→R)
        let g := (Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight) : Fin 2→R)
        let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D d)) y)
        let wgt : Fin (2+(B.b+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
        ∃ (J : Fin 2→Fin (2+(B.b+f))) (c : Fin 2→R),Function.Injective J ∧
          (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) := by
  rcases B.rank_three_initial_pure_pair_until_short_secondary i j ij k ki kj hb P y yl K0 sp rank iz jz u up ab qg with
    win|win|win|⟨H,σ,ss,X,a,J,c,lo,hi,Ji,z,cp,cz,bas,ort⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · rcases (show a=1∨a=2 by omega) with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,J,c,Ji,z,cp,cz,bas,ort⟩)))
    · rcases B.rank_three_initial_pure_pair_secondary_triangle i j ij k ki kj hb P y yl K0 sp rank iz jz u up ab qg
        H σ ss X J Ji c cp z cz bas ort with win|win|win
      · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
      · exact Or.inr (Or.inl win)
      · exact Or.inr (Or.inr (Or.inl win))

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
