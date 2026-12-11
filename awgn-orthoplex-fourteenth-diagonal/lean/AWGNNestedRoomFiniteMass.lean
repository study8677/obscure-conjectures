import AWGNNestedGaugeRatioRoom
import AWGNNestedFiveRawPhysicalEndpoint
import AWGNPairPhysicalMatrix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le finSum_nonneg)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1400000 in
theorem nested_profile_coarse_small_from_weighted {n : Nat}
    (s L : Nat→R) (α N : Nat→Fin n→R)
    (s0 : ∀ t,0≤s t) (L0 : ∀ t,0≤L t) (α0 : ∀ t i,0≤α t i)
    (mass : ∀ t,finSum (α t)=1) (N1 : ∀ t i,1≤N t i)
    (P : RealConverges (fun t=>s t*s t*L t*finSum (fun i=>α t i*N t i)) 0) :
    RealConverges (fun t=>s t*s t*L t) 0 := by
  apply scaled_bound_limit_zero _ _ P (fun t=>mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t))
  intro t
  have H := finSum_le (α t) (fun i=>α t i*N t i) (fun i=>by
    have E := mul_le_mul_of_nonneg_left (N1 t i) (α0 t i)
    simpa only [Lean.Grind.Semiring.mul_one] using E)
  rw [mass t] at H
  have A := mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t))
  simpa only [Lean.Grind.Semiring.mul_one] using A

theorem nested_pair_coarse_gauges_replay {n : Nat}
    (s v L : Nat→R) (α u N : Nat→Fin n→R)
    (vp : ∀ t,0<v t) (αp : ∀ t i,0<α t i) (L0 : ∀ t,0≤L t) (N0 : ∀ t i,0≤N t i)
    (lo : ∀ t i,v t*α t i≤2*u t i) (hi : ∀ t i,u t i≤2*(v t*α t i))
    (Nle : ∀ t i,N t i≤L t*α t i)
    (sm : RealConverges (fun t=>s t*s t*L t*finSum (fun i=>α t i*N t i)) 0) :
    ∀ i j,NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>N t i) (fun t=>N t j) := by
  intro i j
  exact ⟨v,(fun t=>α t i),(fun t=>α t j),L,(fun t=>finSum (fun i=>α t i*N t i)),
    vp,(fun t=>αp t i),(fun t=>αp t j),L0,(fun t=>lo t i),(fun t=>hi t j),(fun t=>Nle t i),
    (fun t=>nonnegative_finSum_term_le (fun i=>α t i*N t i)
      (fun i=>mul_nonneg (le_of_lt (αp t i)) (N0 t i)) j),sm⟩

set_option maxHeartbeats 1800000 in
theorem nested_free_singleton_from_refined_room
    (s κ u r μ N : Nat→R) (c U K : R)
    (_sp : ∀ t,0<s t) (kp : ∀ t,0<κ t) (up : ∀ t,0<u t) (μp : ∀ t,0<μ t)
    (N0 : ∀ t,0≤N t)
    (sL : RealConverges s 0) (shr : RealConverges (fun t=>s t*N t) 0)
    (fine : RealConverges (fun t=>s t/(κ t*μ t)) 0) (κL : RealConverges κ K)
    (uL : RealConverges u U) (rL : RealConverges (fun t=>κ t*r t/u t) c) :
    NestedFreeAtomRoom s (fun t=>1+r t) μ N := by
  have A := limit_mul _ _ _ _ sL shr
  rw [AwgnFieldToolkit.zero_mul] at A
  have Eq t : s t*(s t*N t)=s t*s t*N t := by grind only
  have B := nested_room_product_unscale s κ μ kp μp K fine κL
  have C := nested_free_left_blend_scale s κ u r μ c U kp up μp B fine uL rL
  exact ⟨μ,fun _=>1,N,μp,(fun _=>by grind only),N0,
    (fun t=>by have P := μp t;grind only),(fun t=>by grind only),by simpa only [Eq] using A,C⟩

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
