import AWGNFourteenthFourTailSecondaryRetainedTetrahedronSpare
import AWGNFourteenthFourTailSecondaryRetainedTetrahedronTriple
import AWGNFourteenthHeightEightLastFourPositiveTerminal
import AWGNFourteenthHeightEightLastThreePositiveTerminal
import AWGNFourteenthHeightEightLastGuardAfterInitialActivation
import AWGNFourteenthHeightEightLastDisjointTerminal
import AWGNFourteenthFourTailSecondaryRetainedPairSpare
import AWGNFourteenthFourTailSecondaryRetainedTriangleSpare
import AWGNFourteenthFourTailSecondaryRetainedPairTriple
import AWGNFourteenthFourTailSecondaryRetainedTriangleTriple
import AWGNFourteenthTwoGuardHistoryFourTailLine
import AWGNFourteenthLastTwoSupportRoutesSevenResidual
import AWGNFourteenthSecondaryOpposedSupportRoutesSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 10000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_two_macros_two_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (nonFull : ¬B.full_guards_single_macro P) (nonOpp : ¬B.opposed_two_macros P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  have key : f+h-7=f+1 := by omega
  by_cases four : B.last_four_positive P
  · obtain ⟨i,j,d,e,c,a,b,ij,de,iz,jz,cp,ap,bp,rel,VI⟩ := four
    exact Or.inr (B.height_eight_four_positive_terminal hq hb hh P i j ij d e de iz jz c a b cp ap bp rel VI K0 sp y yl)
  · rcases B.last_two_support_routes hq hb P dep nonFull nonOpp four with one|three
    · obtain ⟨i,j,d,e,c,ij,de,iz,cp,re⟩ := one
      obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij d P iz c cp re K0 sp y yl
      have rank : B.k i+B.k j=4 := by
        have sum := B.two_tail_count hq i j ij
        have ct := B.height_count
        omega
      have choices : B.k j=1 ∨ B.k j=2 ∨ B.k j=3 := by
        have a:=B.kpos i;have b:=B.kpos j
        omega
      rcases H.height_eight_after_activation_with_spare_guard hq hb hh ij e de iz c cp re sp yl with term|dep'
      · exact Or.inl (by simpa only [key] using term)
      · rcases H.secondary_dependency_routes e de sp dep' with tri|boundary
        · rcases choices with pair|triangle|tetra
          · exact Or.inr (H.four_tail_secondary_positive_with_retained_pair_terminal rank pair e de c cp re tri K0 sp yl)
          · exact Or.inr (H.four_tail_secondary_positive_with_retained_triangle_terminal rank triangle e de c cp re tri K0 sp yl)
          · exact Or.inr (H.four_tail_secondary_positive_with_retained_tetrahedron_terminal rank tetra e de c cp re tri K0 sp yl)
        · obtain ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,br⟩ := H.secondary_boundary_routes e boundary
          rcases br with both|⟨wz,b,bp,anti⟩|⟨jz,b,bp,anti⟩
          · have data : H.secondOpposedMacros := ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,both⟩
            rcases choices with pair|triangle|tetra
            · exact Or.inr (H.four_tail_secondary_with_retained_pair_and_spare_terminal rank pair e de c cp re data K0 sp yl)
            · exact Or.inr (H.four_tail_secondary_with_retained_triangle_and_spare_terminal rank triangle e de c cp re data K0 sp yl)
            · exact Or.inr (H.four_tail_secondary_with_retained_tetrahedron_and_spare_terminal rank tetra e de c cp re data K0 sp yl)
          · have xMv : coordSize x=1 := by rwa [wz,AwgnFieldToolkit.zero_add] at xM
            obtain ⟨J⟩ := H.old_absorbs_spare e de c cp re κ ks x D b bp anti xMv K0 sp yl (wz ▸ wL) xL xG
            exact J.four_tail_final_line rank K0 sp yl
          · simpa only [key] using H.height_eight_disjoint_activation_terminal hq hb hh e ij de c b cp bp iz jz re anti K0 sp yl
    · obtain ⟨i,j,d,e,c,a,ij,de,iz,jz,cp,ap,rel⟩ := three
      exact Or.inr (by simpa only [key] using B.height_eight_two_macros_one_guard_terminal hq hb hh P i j d e ij de iz jz c a cp ap rel K0 sp y yl)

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
