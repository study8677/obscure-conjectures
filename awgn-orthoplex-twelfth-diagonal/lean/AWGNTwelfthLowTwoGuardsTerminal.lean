import AWGNTwelfthTwoGuardPredicates
import AWGNTwelfthAfterSixPure
import AWGNTenthLowAllGuardsSecondPairSixResidual
import AWGNTenthLastFourPositiveTerminalSixResidual
import AWGNTenthLastTwoSupportRoutesSixResidual
import AWGNTenthLastThreePositiveTerminalSixResidual
import AWGNTenthLastSecondaryTripleTerminalSixResidual
import AWGNTenthSecondaryOpposedSupportRoutesSixResidual
import AWGNTenthSecondaryMacrosSpareTerminalSixResidual
import AWGNTenthSecondaryOldPairFinishSixResidual
import AWGNTenthLastDisjointTerminalSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent coordinates)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem TenthLowFamilyLabelsSixResidual.two_guards_low_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (small : h≤6)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (old : ¬B.opposed_two_macros P) (hk : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+h-6)) ∨ OneMacroTerminalSixResidual base Z B.F (f+h-6) := by
  classical
  have census := B.last_two_guard_census hq hb small
  by_cases prev : B.full_guards_single_macro P
  · obtain ⟨i,j,c,ij,iz,cp,re⟩ := prev
    obtain ⟨H⟩ := B.low_all_guards_initial_activation i j ij P iz c cp re hk sp y yl
    rcases H.after_activation_terminal_or_opposed hq hb small ij sp yl with term|both
    · exact Or.inl term
    · exact Or.inr (H.second_opposed_pair_terminal hq hb small ij (census.2.2.2 j) both hk sp yl)
  by_cases four : B.last_four_positive P
  · obtain ⟨i,j,d,e,c,a,b,ij,de,iz,jz,cp,ap,bp,re,VI⟩ := four
    have out := B.last_four_positive_terminal hq hb small P i j ij d e de iz jz c a b cp ap bp re VI hk sp y yl
    exact Or.inr (by simpa only [show f+h-6=f by have hh:=census.1;omega] using out)
  rcases B.last_two_support_routes hq hb P dep prev old four with route|route
  · obtain ⟨i,j,d,e,c,ij,de,iz,cp,re⟩ := route
    obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij d P iz c cp re hk sp y yl
    rcases H.after_activation_with_spare_guard hq hb small ij e de iz c cp re sp yl with term|dep'
    · exact Or.inl term
    · rcases H.secondary_dependency_routes e de sp dep' with tri|boundary
      · exact Or.inr (H.second_positive_triple_terminal hq hb small ij e de c cp re tri hk sp yl)
      · obtain ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,br⟩ := H.secondary_boundary_routes e boundary
        rcases br with both|spare
        · have data : H.secondOpposedMacros := ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,both⟩
          exact Or.inr (H.secondary_macros_with_spare_terminal hq hb small ij e de c cp re data hk sp yl)
        · rcases spare with ⟨wz,b,bp,anti⟩|⟨jz,b,bp,anti⟩
          · have xMv : coordSize x=1 := by rwa [wz,AwgnFieldToolkit.zero_add] at xM
            obtain ⟨J⟩ := H.old_absorbs_spare e de c cp re κ ks x D b bp anti xMv hk sp yl (wz ▸ wL) xL xG
            rcases J.after_double_activation_terminal_or_opposed hq hb small ij sp yl with term|pair
            · exact Or.inl term
            · exact Or.inr (J.double_activation_opposed_pair_terminal hq hb small ij pair hk sp yl)
          · exact H.disjoint_activation_terminal hq hb small e ij de c b cp bp iz jz re anti hk sp yl
  · obtain ⟨i,j,d,e,r,c,ij,de,iz,jz,rp,cp,re⟩ := route
    exact Or.inr (B.two_macros_one_guard_terminal hq hb small P i j d e ij de iz jz r c rp cp re hk sp y yl)
end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
