import AWGNNestedFiveEntryCensus
import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1800000 in
theorem nested_gauge_calibration_from_ratio
    (x y : Nat→R) (L : R) (xp : ∀ t,0<x t) (yp : ∀ t,0<y t) (Lp : 0<L)
    (Lx : RealConverges (fun t=>x t/y t) L) :
    ∃ lo hi : R,0<lo ∧ 0<hi ∧ (∀ t,lo*y t≤x t) ∧ (∀ t,x t≤hi*y t) := by
  obtain ⟨hi,hip,X⟩ := dual_global_positive_bound_of_convergence _ _ Lx
  have inv := convergent_inverse_of_positive_limit _ _ Lp Lx
  obtain ⟨B,Bp,Y⟩ := dual_global_positive_bound_of_convergence _ _ inv
  refine ⟨1/B,hi,inverse_positive_of_positive _ Bp,hip,?_,?_⟩
  · intro t
    have c := (dual_positive_quantities_nonzero _ _ (xp t) (yp t)).2.2.2
    have E := div_mul_cancel (a:=1) (show x t/y t≠0 by grind only)
    have I := div_mul_cancel (a:=x t) (show y t≠0 by have P:=yp t;grind only)
    have S := div_mul_cancel (a:=1) (show B≠0 by grind only)
    have J : (1/(x t/y t))*x t=y t := by grind only
    have Q := (realAbs_bounds (1/(x t/y t))).2.2
    have Z := Y t
    have W : y t≤B*x t := by
      have A := mul_le_mul_of_nonneg_right (show 1/(x t/y t)≤B by grind only) (le_of_lt (xp t))
      grind only
    have B0 := le_of_lt (inverse_positive_of_positive _ Bp)
    have A := mul_le_mul_of_nonneg_left W B0
    grind only
  · intro t
    have H := (realAbs_bounds (x t/y t)).2.2
    have J := X t
    have E := div_mul_cancel (a:=x t) (show y t≠0 by have P:=yp t;grind only)
    have P := mul_le_mul_of_nonneg_right (show x t/y t≤hi by grind only) (le_of_lt (yp t))
    grind only

set_option maxHeartbeats 1800000 in
theorem nested_sharp_gauges_from_two_sided_calibration
    (s ui uj D g h η : Nat→R) (li lj hi hj C : R)
    (gp : ∀ t,0<g t) (hp : ∀ t,0<h t) (ηp : ∀ t,0<η t)
    (lip : 0<li) (ljp : 0<lj) (hi0 : 0≤hi) (hj0 : 0≤hj) (C0 : 0≤C)
    (il : ∀ t,li*η t*g t≤ui t) (ih : ∀ t,ui t≤hi*η t*g t)
    (jl : ∀ t,lj*η t*h t≤uj t) (jh : ∀ t,uj t≤hj*η t*h t)
    (bd : ∀ t,(g t*h t)*D t≤C)
    (gL : RealConverges (fun t=>s t/g t) 0) (hL : RealConverges (fun t=>s t/h t) 0) :
    NestedDirectedSharpGauges s ui uj D ∧ NestedDirectedSharpGauges s uj ui D := by
  refine ⟨⟨g,h,η,li,hj,C,gp,hp,ηp,lip,hj0,C0,il,jh,bd,gL⟩,?_⟩
  exact ⟨h,g,η,lj,hi,C,hp,gp,ηp,ljp,hi0,C0,jl,ih,fun t=>by
    have H:=bd t
    grind only,hL⟩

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
