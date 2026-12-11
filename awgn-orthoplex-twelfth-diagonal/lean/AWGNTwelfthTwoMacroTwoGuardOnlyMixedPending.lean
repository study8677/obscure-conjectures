import AWGNTwelfthTwoMacrosTwoGuardsTetradAuto
import AWGNTwelfthTwoMacrosOneGuardSpare
import AWGNTwelfthTwoMacroAllGuardsLine
import AWGNTenthLastTwoSupportRoutesSixResidual
import AWGNTenthOpposedMacrosAnyGuardsSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 12000000 in
theorem TenthLowFamilyLabelsSixResidual.two_macro_two_guards_only_mixed_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    B.one_macro_one_guard P := by
  classical
  have hc := B.height_count
  have a : B.a=3 := by omega
  have tails i j (ij : i≠j) : B.k i+B.k j=3 := (B.two_tail_count hq i j ij).trans a
  by_cases opp : B.opposed_two_macros P
  · obtain ⟨i,j,r,ij,iz,jz,rp,op⟩ := opp
    have R0 := B.opposed_macros_any_guards_terminal hq (by omega) P i j ij iz jz r rp op K0 sp y yl
    exact Or.inl (by simpa only [show f+h-6=f+1 by omega] using R0)
  by_cases allG : B.full_guards_single_macro P
  · obtain ⟨i,j,c,ij,iz,cp,re⟩ := allG
    have sz : B.k i+B.b+B.k j=5 := by have S:=tails i j ij;omega
    rcases B.two_macro_three_tail_all_guards_line P i j ij sz iz c cp re K0 sp y yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inl one
  by_cases four : B.last_four_positive P
  · obtain ⟨i,j,d,e,r,u,w,ij,de,iz,jz,rp,up,wp,re,VI⟩ := four
    exact Or.inl (B.rank_three_two_macros_two_guards_full_tetrad_auto_terminal P i j ij (tails i j ij)
      d e de iz jz r u w rp up wp re VI K0 sp y yl)
  rcases B.last_two_support_routes hq hb P dep allG opp four with mixed|three
  · exact Or.inr (Or.inr mixed)
  obtain ⟨i,j,d,l,r,c,ij,dl,iz,jz,rp,cp,re⟩ := three
  exact Or.inl (B.two_three_tail_macros_one_guard_with_spare_terminal hq hb hh P i j d l
    ij dl iz jz r c rp cp re K0 sp y yl)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
