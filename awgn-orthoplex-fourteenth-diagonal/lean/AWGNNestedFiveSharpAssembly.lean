import AWGNNestedFiveRawPhysicalEndpoint
import AWGNNestedGaugeRatioRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2300000 in
theorem nested_five_sharp_gauges_cases {d : Nat}
    (s : Nat→R) (u : Nat→Fin 5→R) (Z : Nat→Fin 5→Fin d→R) (K : R) :
    let P := fun i j=>NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>K-dot (Z t i) (Z t j))
    (∀ i j,P (exteriorSiteA i) (exteriorSiteB j) ∧ P (exteriorSiteB j) (exteriorSiteA i)) →
    (∀ i,P (exteriorSiteA i) exteriorSiteD ∧ P exteriorSiteD (exteriorSiteA i)) →
    (∀ i,P (exteriorSiteB i) exteriorSiteD ∧ P exteriorSiteD (exteriorSiteB i)) →
    ∀ i j,exteriorGroups i≠exteriorGroups j→P i j := by
  intro P ab ad bd
  refine exterior_sites_cases (fun i=>∀ j,exteriorGroups i≠exteriorGroups j→P i j) ?_ ?_ ?_
  · intro i
    refine exterior_sites_cases (fun j=>exteriorGroups (exteriorSiteA i)≠exteriorGroups j→P (exteriorSiteA i) j) ?_ ?_ ?_
    · intro j h;exact False.elim (h (by simp only [exteriorGroups,exteriorSites_A]))
    · exact fun j _=>(ab i j).1
    · exact fun _=>(ad i).1
  · intro i
    refine exterior_sites_cases (fun j=>exteriorGroups (exteriorSiteB i)≠exteriorGroups j→P (exteriorSiteB i) j) ?_ ?_ ?_
    · exact fun j _=>(ab j i).2
    · intro j h;exact False.elim (h (by simp only [exteriorGroups,exteriorSites_B]))
    · exact fun _=>(bd i).1
  · refine exterior_sites_cases (fun j=>exteriorGroups exteriorSiteD≠exteriorGroups j→P exteriorSiteD j) ?_ ?_ ?_
    · exact fun j _=>(ad j).2
    · exact fun j _=>(bd j).2
    · exact fun h=>False.elim (h rfl)

set_option maxHeartbeats 1800000 in
theorem nested_sharp_gauges_both_orientations {d : Nat}
    (s ui uj g h η : Nat→R) (X Y : Nat→Fin d→R) (K li lj hi hj C : R)
    (gp : ∀ t,0<g t) (hp : ∀ t,0<h t) (ηp : ∀ t,0<η t)
    (lip : 0<li) (ljp : 0<lj) (hi0 : 0≤hi) (hj0 : 0≤hj) (C0 : 0≤C)
    (il : ∀ t,li*η t*g t≤ui t) (ih : ∀ t,ui t≤hi*η t*g t)
    (jl : ∀ t,lj*η t*h t≤uj t) (jh : ∀ t,uj t≤hj*η t*h t)
    (bd : ∀ t,(g t*h t)*(K-dot (X t) (Y t))≤C)
    (gL : RealConverges (fun t=>s t/g t) 0) (hL : RealConverges (fun t=>s t/h t) 0) :
    NestedDirectedSharpGauges s ui uj (fun t=>K-dot (X t) (Y t)) ∧
    NestedDirectedSharpGauges s uj ui (fun t=>K-dot (Y t) (X t)) := by
  have T := nested_sharp_gauges_from_two_sided_calibration s ui uj (fun t=>K-dot (X t) (Y t)) g h η
    li lj hi hj C gp hp ηp lip ljp hi0 hj0 C0 il ih jl jh bd gL hL
  exact ⟨T.1,by simpa only [dot_comm (Y _) (X _)] using T.2⟩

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
