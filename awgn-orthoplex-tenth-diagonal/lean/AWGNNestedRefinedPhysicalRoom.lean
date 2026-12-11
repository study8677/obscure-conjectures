import AWGNNestedOldCrossPhysical
import AWGNNestedCompactGaugeGap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2200000 in
theorem nested_refined_physical_rooms {a : Nat}
    (s w lam z μ κ : Nat→R) (α Θ : Nat→Fin a→R) (c K : R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (lp : ∀ t,0<lam t) (zp : ∀ t,0<z t)
    (μp : ∀ t,0<μ t) (κp : ∀ t,0<κ t) (αp : ∀ t i,0<α t i) (Θp : ∀ t i,0<Θ t i)
    (lo : ∀ t i,lam t*α t i≤2*Θ t i)
    (sw : RealConverges (fun t=>s t/w t) 0)
    (sa : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (sz : RealConverges (fun t=>s t/z t) 0)
    (cp : 0<c) (old : RealConverges (fun t=>(w t/lam t)*μ t/z t) c)
    (gap : RealConverges (fun t=>(w t/lam t)/κ t) 0) (Klim : RealConverges κ K) :
    (∀ i,RealConverges (fun t=>s t/(κ t*Θ t i)) 0) ∧
    RealConverges (fun t=>s t/(κ t*μ t)) 0 ∧
    RealConverges (fun t=>s t/(κ t*lam t)) 0 ∧ RealConverges (fun t=>s t/lam t) 0 := by
  let g := fun t=>w t/lam t
  have gp t := (dual_positive_quantities_nonzero _ _ (wp t) (lp t)).2.2.2
  have s0 t := le_of_lt (sp t)
  have gW t : g t*lam t=w t :=
    div_mul_cancel (show lam t≠0 by have P:=lp t;grind only)
  have fA i : RealConverges (fun t=>s t/(κ t*Θ t i)) 0 := by
    have A t : w t*α t i≤2*(g t*Θ t i) := by
      have P := mul_le_mul_of_nonneg_left (lo t i) (le_of_lt (gp t))
      have T := gW t
      grind only
    exact nested_fine_room_product s g κ (fun t=>Θ t i) gp κp (fun t=>Θp t i)
      (nested_room_from_pointwise_comparison s (fun t=>w t*α t i) (fun t=>g t*Θ t i)
        2 s0 (fun t=>mul_pos (wp t) (αp t i)) (fun t=>mul_pos (gp t) (Θp t i))
        (by grind only) A (sa i)) gap
  obtain ⟨l,h,lP,_,Lc,_⟩ := nested_gauge_calibration_from_ratio
    (fun t=>g t*μ t) z c (fun t=>mul_pos (gp t) (μp t)) zp cp old
  have D t : z t≤(1/l)*(g t*μ t) := by
    have A := mul_le_mul_of_nonneg_left (Lc t) (le_of_lt (inverse_positive_of_positive _ lP))
    have B := div_mul_cancel (a:=1) (show l≠0 by grind only)
    grind only
  have fD := nested_fine_room_product s g κ μ gp κp μp
    (nested_room_from_pointwise_comparison s z (fun t=>g t*μ t) (1/l) s0 zp (fun t=>mul_pos (gp t) (μp t))
      (le_of_lt (inverse_positive_of_positive _ lP)) D sz) gap
  have fL := nested_fine_room_product s g κ lam gp κp lp (by simpa only [gW] using sw) gap
  exact ⟨fA,fD,fL,nested_room_product_unscale s κ lam κp lp K fL Klim⟩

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
