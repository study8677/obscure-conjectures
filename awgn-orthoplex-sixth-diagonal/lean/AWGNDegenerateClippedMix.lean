import AWGNDegenerateSignReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

noncomputable def negativeRayPart (r : R) : R := by
  classical
  exact if r<0 then -r else 0

noncomputable def clippedRayLeft (r : R) : R := 1/(1+negativeRayPart r)
noncomputable def clippedRayRight (r : R) : R := negativeRayPart r/(1+negativeRayPart r)

theorem negative_ray_part_bounds (r : R) :
    0≤negativeRayPart r ∧ negativeRayPart r≤realAbs r := by
  classical
  have H := realAbs_bounds r
  by_cases Q : r<0 <;> simp only [negativeRayPart,Q,ite_true,ite_false] <;> grind

theorem clipped_ray_weights (r : R) :
    0<clippedRayLeft r ∧ clippedRayLeft r≤1 ∧ 0≤clippedRayRight r ∧
    clippedRayLeft r+clippedRayRight r=1 ∧ clippedRayRight r=clippedRayLeft r*negativeRayPart r :=
  cancellation_convex_pair _ (negative_ray_part_bounds r).1

/-- Cancel the negative part only. This avoids any extraction according to
the sign, including sequences whose sign changes infinitely often. -/
theorem clipped_ray_cross_budget (K U rr H a b : R)
    (hK : 0≤K+b) (hU : U≤K) (hH : 0≤H) (ha : a≤1/2)
    (herr : realAbs (U-rr*H)≤a*(K-U)+b) :
    let θ := clippedRayLeft rr
    let γ := clippedRayRight rr
    θ*(K-U)≤2*(K+b)+2*γ*H ∧
    0≤(θ*rr+γ)*H ∧ (θ*rr+γ)*H≤K+b := by
  intro θ γ
  have W := upper_projection_from_relative_budget K U (rr*H) a b hU (by grind) herr
  by_cases neg : rr<0
  · have N : negativeRayPart rr= -rr := by simp [negativeRayPart,neg]
    have E := weighted_negative_projected_deficit K U (negativeRayPart rr) H a b hK hU ha
      (negative_ray_part_bounds rr).1 (by rw [N];simpa only [show - -rr=rr by grind] using herr)
    change θ*(K-U)≤2*(K+b)+2*γ*H at E
    have Q : γ=θ*negativeRayPart rr := (clipped_ray_weights rr).2.2.2.2
    rw [N] at Q
    refine ⟨E,?_⟩
    change 0≤(θ*rr+γ)*H ∧ (θ*rr+γ)*H≤K+b
    have Eq : (θ*rr+γ)*H=0 := by grind
    rw [Eq]
    exact ⟨AwgnFieldToolkit.le_refl,hK⟩
  · have N : negativeRayPart rr=0 := by simp [negativeRayPart,neg]
    have t1 : θ=1 := by dsimp [θ,clippedRayLeft];rw [N];grind
    have t0 : γ=0 := by dsimp [γ,clippedRayRight];rw [N];grind
    have E := relative_deficit_upper K U (rr*H) a b hU ha herr
    have Z := AwgnFieldToolkit.mul_nonneg (show 0≤rr by grind) hH
    change θ*(K-U)≤2*(K+b)+2*γ*H ∧ 0≤(θ*rr+γ)*H ∧ (θ*rr+γ)*H≤K+b
    rw [t1,t0]
    exact ⟨by grind,by grind,by grind⟩

theorem clipped_ray_scale (r n P c : R) (hn : 0≤n) (h : realAbs r*n≤c*P) :
    clippedRayRight r*n≤c*clippedRayLeft r*P := by
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (negative_ray_part_bounds r).2 hn
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
    (AwgnFieldToolkit.le_trans A h) (AwgnFieldToolkit.le_of_lt (clipped_ray_weights r).1)
  have G := (clipped_ray_weights r).2.2.2.2
  grind

theorem orthogonal_residual_squared_le_source {m d : Nat} (V : Fin m→Fin d→R)
    (hi : AwgnFieldProjection.CoordinateIndependent V) (X : Fin d→R) :
    dot (orthogonalResidual V hi X) (orthogonalResidual V hi X)≤dot X X := by
  let U := orthogonalResidual V hi X
  let P := coordinates V (projectionCoefficients V hi X)
  have E : (fun j=>X j-U j)=P := by
    funext j
    dsimp [U,P,orthogonalResidual]
    grind
  have Q : dot U P=0 := by
    unfold P
    rw [AwgnFieldProjection.dot_coordinates]
    have eq : (fun i=>projectionCoefficients V hi X i*dot U (V i))=(fun _=>0) := by
      funext i
      rw [AwgnFieldProjection.dot_comm U (V i)]
      have H : dot (V i) U=0 := orthogonal_residual_spec V hi X i
      rw [H,AwgnFieldToolkit.mul_zero]
    rw [eq,AwgnFieldProjection.finSum_zero]
  have h : dot P P=dot X P := by
    calc
      _ = dot P (fun j=>X j-U j) := congrArg (dot P) E.symm
      _ = _ := by rw [AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_comm P U,Q,AwgnFieldProjection.dot_comm P X];grind
  have K := orthogonal_residual_pair V hi X X
  change dot X X=dot U U+dot X P at K
  rw [←h] at K
  have H := AwgnFieldProjection.dot_self_nonneg P
  grind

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
