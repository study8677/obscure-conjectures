import AWGNOwnedProjectionLimitEnvelope

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)

theorem frame_zero_limit_of_absolute_envelope (x y : Nat→R) (a : R)
    (hx : RealConverges x a) (hy : RealConverges y 0)
    (h : ∃ N,∀ t,N≤t→realAbs (x t)≤y t) : a=0 := by
  have P := limit_real_abs_general _ _ hx
  have Q := limit_preserves_le _ _ _ _ P hy h
  have D := realAbs_bounds a
  grind only

/-- Bounded normalized profiles are preserved by projection whenever their
frame dot envelopes vanish. This needs no choice of planar coordinates. -/
theorem normalized_profile_limit_through_moving_frame {n d : Nat}
    (e : Nat→Fin n→Fin d→R) (e0 : Fin n→Fin d→R)
    (x : Nat→Fin d→R) (x0 : Fin d→R)
    (he : ∀ i j,RealConverges (fun t=>e t i j) (e0 i j))
    (hx : ∀ j,RealConverges (fun t=>x t j) (x0 j))
    (D : Nat→Fin n→Fin n→R) (Y : Nat→Fin n→R)
    (hD : ∀ i j,RealConverges (fun t=>D t i j) 0)
    (hY : ∀ i,RealConverges (fun t=>Y t i) 0)
    (cap : ∃ N,∀ t,N≤t→
      (∀ i j,realAbs (axisDefect (e t) i j)≤D t i j) ∧
      (∀ i,realAbs (dot (e t i) (x t))≤Y t i)) :
    ∀ j,RealConverges (fun t=>movingResidual e x t j) (x0 j) := by
  classical
  obtain ⟨N,H⟩ := cap
  have gram i j : axisDefect e0 i j=0 := by
    apply frame_zero_limit_of_absolute_envelope _ _ _ _ (hD i j) ⟨N,fun t nt=>(H t nt).1 i j⟩
    exact limit_sub _ _ _ _ (limit_const (if i=j then (1:R) else 0)) (limit_dot _ _ _ _ (he i) (he j))
  have ind : CoordinateIndependent e0 := by
    apply axis_independence_from_small_profile e0 (fun _=>0) 0 (by grind only)
      (fun _=>by grind only) (by grind only)
    intro i j
    rw [gram]
    unfold realAbs
    simp [AwgnFieldToolkit.zero_mul]
  have normal i : dot (e0 i) x0=0 :=
    frame_zero_limit_of_absolute_envelope _ _ _ (limit_dot _ _ _ _ (he i) hx) (hY i)
      ⟨N,fun t nt=>(H t nt).2 i⟩
  exact moving_residual_limit e e0 x x0 ind he hx normal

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
