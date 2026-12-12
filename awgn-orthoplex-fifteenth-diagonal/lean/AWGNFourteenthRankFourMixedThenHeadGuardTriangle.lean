import AWGNFourteenthHistoryCoverGuardTriangleWithRetained
import AWGNFourteenthMixedPairHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_head_guard_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (g d : Fin B.b) (dg : d≠g) (rank : B.k i+(B.k k+B.k l)=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (v₀ : R) (v₀p : 0<v₀)
    (first : ∀ a,(P.cov i).pk.val a+v₀*v (B.D g) a=0)
    (gd : dot (v (B.D g)) (v (B.D d))=0)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0)
    (r u : R) (rp : 0<r) (up : 0<u)
    (opp : X.val=(fun a=> -(r*(P.cov k).pk.val a+u*v (B.D d) a)))
    (ind : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D d))))
    (klP : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (glP : dot (v (B.D d)) (P.cov l).pk.val=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) g P iz v₀ v₀p first K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) g P iz v₀ v₀p first K0 sp y yl
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  have da b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have eg a : dot (E a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D d))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gd) a
  exact B.history_cover_guard_triangle_with_retained k l kl d P K0 sp y yl (by omega) H.stage
    H.mem H.inj Kp.jdis Q.jdis da H.fdis H.pInd H.pW H.pY Kp.pTail Q.pTail eg
    σ ss X xz kz r u rp up opp ind Kp.pJ Q.pJ klP glP ky dy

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
