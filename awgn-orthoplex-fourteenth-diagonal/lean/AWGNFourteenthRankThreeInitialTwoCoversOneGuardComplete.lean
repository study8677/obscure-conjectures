import AWGNFourteenthRankThreeInitialTwoCoversOneGuardUntilSecondaryPairs
import AWGNFourteenthRankThreeTwoCoversOneGuardSecondaryPairKind
import AWGNFourteenthRankThreeTwoCoversOneGuardThenHeadGuardLine
import AWGNFourteenthRankThreeTwoCoversOneGuardThenDisjointPairLine
import AWGNFourteenthRankThreeInitialTwoCoversOneGuardPlane
import AWGNFourteenthRankThreeTwoCoversOneGuardThenTriangle
import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthHistoryCoversPlaneWithSelectedGuards
import AWGNFourteenthMixedTriangleThenPurePairFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_two_covers_one_guard_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+B.k k=3)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (qk : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (qg : ∀ a,dot (P.cov j).pk.val (v (B.D (G a)))=0) (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
  rcases B.rank_three_initial_two_covers_one_guard_until_secondary_pairs P i j k ij ki kj d G Gi gd iz jz tri ind rank K0 sp y yl
    qy dy qk dk qg dg with win|win|win|⟨L,σ,ss,X,J,c,ii,iz',cp,cz,ort⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · obtain ⟨t,z,tz,r,rp,rel,pure,raw,fin⟩ :=
      B.rank_three_two_covers_one_guard_secondary_pair_kind P i j k ij ki kj d G Gi gd iz jz tri ind rank K0 sp y yl
        qy dy qk dk qg dg L σ ss X J ii c cp iz' cz ort
    obtain ⟨z',ne⟩ := (by decide : ∀ z : Fin 2,∃ z',z'≠z) z
    have gne : G z'≠G z := fun e=>ne (Gi e)
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) t with rfl|rfl
    · rcases B.rank_three_two_covers_one_guard_then_head_guard_line i j k ij ki kj d (G z) (G z') gne
        (Ne.symm (gd z)) (Ne.symm (gd z')) P K0 sp y yl rank iz jz tri ind qy dy qk dk (qg z) (dg z) (qg z') (dg z')
        L σ ss X tz r rp rel (pure 1 (by decide)) (raw z' ne) fin with win|win|win
      · exact Or.inr (Or.inr (Or.inr win))
      · exact Or.inr (Or.inl win)
      · exact Or.inr (Or.inr (Or.inl win))
    · rcases B.rank_three_two_covers_one_guard_then_disjoint_pair_line i j k ij ki kj d (G z) (G z') gne
        (Ne.symm (gd z)) (Ne.symm (gd z')) P K0 sp y yl rank iz jz tri ind qy dy qk dk (qg z) (dg z) (qg z') (dg z')
        L tz r rp rel (raw z' ne) with win|win
      · exact Or.inr (Or.inr (Or.inr win))
      · exact Or.inr (Or.inr (Or.inl win))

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
