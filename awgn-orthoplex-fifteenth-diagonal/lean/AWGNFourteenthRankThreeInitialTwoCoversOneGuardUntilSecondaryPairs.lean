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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_two_covers_one_guard_until_secondary_pairs {m n f h : Nat}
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
    ∃ L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d))
        (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
          (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))),
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,∃ X : HistoricalCompactOn L P.W0 ω v σ,
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D (G d))) y)
        let wgt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        ∃ (J : Fin 2→Fin (2+(2+f))) (c : Fin 2→R),Function.Injective J ∧
          (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) := by
  rcases B.rank_three_initial_two_covers_one_guard_plane P i j k ij ki kj d G Gi gd iz jz tri ind rank K0 sp y yl
    qy dy qk dk qg dg with win|⟨L,σ,ss,X,a,J,c,lo,hi,ii,iz',cp,cz,bas,ort,full⟩
  · exact Or.inl win
  · rcases (show a=1∨a=2 from by omega) with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨L,σ,ss,X,J,c,ii,iz',cp,cz,ort⟩))
    · rcases B.rank_three_two_covers_one_guard_then_triangle P i j k ij ki kj d G Gi gd iz jz tri ind rank K0 sp y yl
        qy dy qk dk qg dg L σ ss X J ii c cp iz' cz bas ort (full rfl) with win|win
      · exact Or.inr (Or.inl win)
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
