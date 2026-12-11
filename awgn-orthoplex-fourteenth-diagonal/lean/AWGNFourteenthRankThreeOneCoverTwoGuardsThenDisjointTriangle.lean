import AWGNFourteenthHistoryAndDisjointGuardTriangleFullSpan
import AWGNFourteenthSelectedGuardsHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_one_cover_two_guards_then_disjoint_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (d : Fin B.b) (dg : ∀ g,G g≠d) (rank : B.k i+(B.k k+B.k l)=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowSomeGuardsInitialActivationSevenResidual B i j₀ G P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (v₀ : Fin 2→R) (v₀p : ∀ a,0<v₀ a)
    (first : (P.cov i).pk.val=(fun a=> -(AwgnFieldProjection.coordinates (fun t=>v (B.D (G t))) v₀ a)))
    (gd : ∀ a,dot (v (B.D (G a))) (v (B.D d))=0)
    (Gk : ∀ a,dot (v (B.D (G a))) (P.cov k).pk.val=0)
    (Gl : ∀ a,dot (v (B.D (G a))) (P.cov l).pk.val=0)
    (Gy : ∀ a b,dot (v (B.D (G a))) (y b)=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov k).pk.val (P.cov l).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>v (B.D d))))
    (ly : ∀ a,dot (P.cov l).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨Kp⟩ := B.low_some_guards_initial_activation i k (Ne.symm ki) G Gi P iz v₀ v₀p first Gk K0 sp y yl Gy
  obtain ⟨Q⟩ := B.low_some_guards_initial_activation i l (Ne.symm li) G Gi P iz v₀ v₀p first Gl K0 sp y yl Gy
  have da := H.ddis d dg
  have eg a : dot (B.activatesSomeProbes i G a) (v (B.D d))=0 := H.pD d dg a gd
  exact B.history_and_disjoint_guard_triangle_full_span k l kl d P K0 sp y yl (by omega)
    H.stage (Nat.zero_lt_succ _) H.mem H.inj H.fdis Kp.jdis Q.jdis da H.pInd H.pW H.pY
    Kp.pTail Q.pTail eg Q.pJ σ ss X kz lz tri ind ly dy (by
      intro L' δ ds Y a
      let M := entryJoin3 (B.A k) (B.A l) (fun _ : Fin 1=>B.D d)
      have sep b c : B.A i b≠M c := by
        refine Fin.addCases (motive:=fun c=>B.A i b≠M c) ?_ ?_ c
        · intro c
          refine Fin.addCases (motive:=fun c=>B.A i b≠M (Fin.castAdd 1 c)) ?_ ?_ c
          · intro c;simpa only [M,entryJoin3_left] using B.dis i k (Ne.symm ki) b c
          · intro c;simpa only [M,entryJoin3_middle] using B.dis i l (Ne.symm li) b c
        · intro c;simpa only [M,entryJoin3_right] using Ne.symm (B.da d i b)
      have gdM g c : B.D (G g)≠M c := by
        refine Fin.addCases (motive:=fun c=>B.D (G g)≠M c) ?_ ?_ c
        · intro c
          refine Fin.addCases (motive:=fun c=>B.D (G g)≠M (Fin.castAdd 1 c)) ?_ ?_ c
          · intro c;simpa only [M,entryJoin3_left] using B.da (G g) k c
          · intro c;simpa only [M,entryJoin3_middle] using B.da (G g) l c
        · intro c;simpa only [M,entryJoin3_right] using fun e=>dg g (B.di e)
      exact B.selected_guards_historical_cross i G P iz v₀ v₀p first L' δ ds Y sep gdM sp a)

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
