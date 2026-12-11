import AWGNNestedCrossGaugeVanish

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1500000 in
theorem comparable_common_scale_ratio_retain_limit
    (F x y X Y a : Nat→R) (lo hi : R)
    (F0 : ∀ t,0≤F t) (xp : ∀ t,0<x t) (Xp : ∀ t,0<X t)
    (y0 : ∀ t,0≤y t) (Y0 : ∀ t,0≤Y t) (_ap : ∀ t,0<a t)
    (lop : 0<lo) (hi0 : 0≤hi)
    (low : ∀ t,lo*a t*x t≤X t) (high : ∀ t,Y t≤hi*a t*y t)
    (L : RealConverges (fun t=>F t*y t/x t) 0) :
    RealConverges (fun t=>F t*Y t/X t) 0 := by
  have TL := dual_scale_const_limit _ (hi/lo) L
  have non t : 0≤F t*Y t/X t := by
    have H := mul_nonneg (mul_nonneg (F0 t) (Y0 t)) (le_of_lt (inverse_positive_of_positive _ (Xp t)))
    grind only
  apply scaled_bound_limit_zero _ _ TL non
  intro t
  let p := F t*Y t/X t
  let q := (hi/lo)*(F t*y t/x t)
  have pX : p*X t=F t*Y t := div_mul_cancel (by have H:=Xp t;grind only)
  have qLo : (hi/lo)*lo=hi := div_mul_cancel (by grind only)
  have qHi : (F t*y t/x t)*x t=F t*y t := div_mul_cancel (by have H:=xp t;grind only)
  have q0 : 0≤q := by
    have A:=mul_nonneg hi0 (le_of_lt (inverse_positive_of_positive _ lop))
    have B:=mul_nonneg (mul_nonneg (F0 t) (y0 t)) (le_of_lt (inverse_positive_of_positive _ (xp t)))
    have J := mul_nonneg A B
    dsimp [q]
    grind only
  have B := mul_le_mul_of_nonneg_right (high t) (F0 t)
  have C := mul_le_mul_of_nonneg_right (low t) q0
  change p≤q
  apply positive_scale_le_cancel (Xp t)
  calc
    _ = F t*Y t := by grind only
    _ ≤ (hi*a t*y t)*F t := by grind only
    _ = (lo*a t*x t)*q := by dsimp [q];grind only
    _ ≤ X t*q := C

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
