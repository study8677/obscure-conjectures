import AWGNEighthPairRegularPhysicalComplete
import AWGNFrameNormalizedProfileLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 4100000 in
theorem physical_mixed_frame_limit_geometry {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G) :
    CoordinateIndependent W0 ∧
    (∀ (D : CentroidBlock m),good D→∀ u : Fin d→R,∀ z : Nat→R,
      (∀ t,0≤z t) → (∀ t,z t*centroidRawProfile (Z t D)=1) →
      (∀ j,RealConverges (fun t=>z t*Z t D j) (u j)) → ∀ i,dot (W0 i) u=0) ∧
    (∀ (D : CentroidBlock m),good D→∀ u : Fin d→R,
      (∀ j,RealConverges (fun t=>Z t D j) (u j)) → ∀ i,dot (W0 i) u=0) := by
  classical
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hw,lim,_,_,gc,xc,_,_,_,_⟩ := fr
  have gram0 i j : axisDefect W0 i j=0 := by
    have DL := limit_sub _ _ _ _ (limit_const (if i=j then (1:R) else 0))
      (limit_dot _ _ _ _ (WL i) (WL j))
    have P := limit_mul _ _ _ _ (shr _ (og i)) (shr _ (og j))
    rw [AwgnFieldToolkit.zero_mul] at P
    have T := dual_scale_const_limit _ H P
    apply frame_zero_limit_of_absolute_envelope _ _ _ DL T
    refine ⟨0,fun t _=>?_⟩
    have C := gc t i j
    change realAbs (axisDefect (W t) i j)≤H*((s t*centroidRawProfile (Z t (o i)))*(s t*centroidRawProfile (Z t (o j))))
    grind only
  have WI : CoordinateIndependent W0 := by
    apply axis_independence_from_small_profile W0 (fun _=>0) 0 (by grind only) (fun _=>by grind only) (by grind only)
    intro i j
    rw [gram0]
    unfold realAbs
    simp [AwgnFieldToolkit.zero_mul]
  refine ⟨WI,?_,?_⟩
  · intro D Dg u z z0 zP uL i
    have limD := limit_dot _ _ _ _ (WL i) uL
    have T := dual_scale_const_limit _ Q (shr _ (og i))
    apply frame_zero_limit_of_absolute_envelope _ _ _ limD T
    refine ⟨0,fun t _=>?_⟩
    rw [dot_scale_right_real,site_abs_mul_nonnegative _ _ (z0 t),dot_comm]
    have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (xc t D Dg i) (z0 t)
    have M := zP t
    grind only
  · intro D Dg u uL i
    obtain ⟨B,Bp,bnd⟩ := finite_receiver_profiles_have_uniform_bound Z (fun _ : Fin 1=>D) (fun _=>u) (fun _=>uL)
    have T := dual_scale_const_limit _ (Q*B) (shr _ (og i))
    apply frame_zero_limit_of_absolute_envelope _ _ _ (limit_dot _ _ _ _ (WL i) uL) T
    refine ⟨0,fun t _=>?_⟩
    have P := xc t D Dg i
    have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (bnd t 0)
      (mul_nonneg (mul_nonneg Q0 (s0 t)) (centroid_raw_profile_nonneg (Z t (o i))))
    rw [dot_comm]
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
