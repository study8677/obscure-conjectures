import AWGNConvexOppositePairRetune
import AWGNDualThreeBlockScales

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_nonneg le_of_lt div_mul_cancel mul_le_mul_of_nonneg_left)

theorem heavy_inverse_per_source_weight {m : Nat}
    (u α l : Nat→Fin m→R) (l0 : Fin m→R)
    (up : ∀ t i,0<u t i) (ap : ∀ t i,0<α t i) (lp : ∀ t i,0<l t i) (L0 : ∀ i,0<l0 i)
    (uL : ∀ i,RealConverges (fun t=>u t i) 0) (lL : ∀ i,RealConverges (fun t=>l t i) (l0 i))
    (form : ∀ t i,α t i=l t i*u t i/finSum (fun j=>l t j*u t j)) :
    ∀ i,RealConverges (fun t=>u t i/α t i) 0 := by
  let den := fun t=>finSum (fun j=>l t j*u t j)
  have ds : RealConverges den 0 := by
    have H := limit_finSum (fun t j=>l t j*u t j) (fun i=>l0 i*0) (fun i=>limit_mul _ _ _ _ (lL i) (uL i))
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] using H
  intro i
  have E t : l t i*(u t i/α t i)=den t := by
    have dp : 0<den t := by
      have H := AwgnFieldToolkit.mul_pos (lp t i) (up t i)
      have J := finite_sum_entry_le (fun j=>l t j*u t j)
        (fun j=>mul_nonneg (le_of_lt (lp t j)) (le_of_lt (up t j))) i
      change l t i*u t i≤den t at J
      grind only
    have lamEq := div_mul_cancel (a:=l t i*u t i) (show den t≠0 by grind only)
    have U := div_mul_cancel (a:=u t i) (show α t i≠0 by have H:=ap t i;grind only)
    have I := div_mul_cancel (a:=1) (show α t i≠0 by have H:=ap t i;grind only)
    have g := form t i
    change α t i=l t i*u t i/den t at g
    grind only
  have H := recovery_limit_when_weight_positive (fun t=>l t i) (fun t=>u t i/α t i) _ _ (L0 i) (lL i) (by
    rw [funext E];exact ds)
  simpa only [show (0:R)/l0 i=0 by grind only] using H

theorem retuned_heavy_density_dominates (u β γ : Nat→R)
    (up : ∀ t,0≤u t) (bp : ∀ t,0<β t)
    (L : RealConverges (fun t=>u t/β t) 0) (box : ∀ t,β t≤2*γ t) :
    ∃ h : Nat→R,(∀ t,0≤h t) ∧ RealConverges h 0 ∧ ∀ t,u t≤h t*γ t := by
  let h := fun t=>2*(u t/β t)
  have z t : 0≤u t/β t := by
    have H := mul_nonneg (up t) (le_of_lt (inverse_positive_of_positive _ (bp t)))
    grind only
  refine ⟨h,fun t=>by have H:=z t;dsimp [h];grind only,dual_scale_const_limit _ 2 L,fun t=>?_⟩
  have E := div_mul_cancel (a:=u t) (show β t≠0 by have H:=bp t;grind only)
  have J := mul_le_mul_of_nonneg_left (box t) (z t)
  dsimp [h]
  grind only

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
