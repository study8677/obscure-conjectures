import AWGNFourteenthRankThreeInitialPurePairUntilSecondaryPairs
import AWGNFourteenthRankThreePurePairSecondaryPairKind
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_reduce_to_one_activated_pair {m n f h : Nat}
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
    (∃ (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
        (σ : Nat→Nat),∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
          (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
        ∃ d : Fin B.b,X.weight=0 ∧ ∃ r : R,0<r ∧ (∀ a,X.val a+r*v (B.D d) a=0) ∧
          dot (v (B.D d)) (P.cov k).pk.val=0 ∧
          (∀ e,e≠d→dot (v (B.D d)) (v (B.D e))=0) ∧ (∀ b,dot (v (B.D d)) (y b)=0)) ∨
    (∃ d : Fin B.b,(P.cov k).pk.weight=0 ∧ ∃ r : R,0<r ∧
        (∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0) ∧
        (∀ e,e≠d→dot (v (B.D d)) (v (B.D e))=0)) := by
  rcases B.rank_three_initial_pure_pair_until_secondary_pairs i j ij k ki kj hb P y yl K0 sp rank iz jz u up ab qg with
    win|win|win|win|⟨H,σ,ss,X,J,c,Ji,z,cp,cz,bas,ort⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · obtain ⟨a,d,az,r,rp,eq,macroOrth,raw,fin⟩ :=
      B.rank_three_initial_pure_pair_secondary_pair_kind i j k ki kj hb P y yl sp rank qg H σ ss X
        J Ji c cp z cz bas ort
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨H,σ,ss,X,d,az,r,rp,eq,macroOrth 1 (by decide),raw,fin⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d,az,r,rp,eq,raw⟩))))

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
