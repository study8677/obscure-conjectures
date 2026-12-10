import AWGNPairWeightedProjection
import AWGNSharedDeficitBootstrap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum finSum_scale CoordinateIndependent)

theorem zero_rhs_projection_weighted_charge {n d : Nat}
    (W : Fin n→Fin d→R) (hi : CoordinateIndependent W) (Q : Fin d→R)
    (N : Fin n→R) (H s : R) (i : Fin n)
    (_N0 : ∀ j,0≤N j) (_H0 : 0≤H) (_s0 : 0≤s)
    (G : ∀ j,realAbs (axisDefect W i j)≤(H*(s*s))*N i*N j)
    (zero : dot (W i) Q=0) :
    realAbs (projectionCoefficients W hi Q i)≤
      (H*(s*N i))*finSum (fun j=>(s*N j)*realAbs (projectionCoefficients W hi Q j)) := by
  let c := projectionCoefficients W hi Q
  have eq : c i=finSum (fun j=>axisDefect W i j*c j) := by
    have L := projection_as_gram_solve W hi Q i
    rwa [dot_comm Q,zero,AwgnFieldToolkit.zero_add] at L
  have h j : realAbs (axisDefect W i j*c j)≤
      (H*(s*N i))*((s*N j)*realAbs (c j)) := by
    have B := abs_product_of_caps _ _ _ _ (G j) (AwgnFieldToolkit.le_refl (a:=realAbs (c j)))
    exact AwgnFieldToolkit.le_trans B (by grind only)
  have K := abs_sum_of_caps _ _ h
  rw [finSum_scale] at K
  change realAbs (c i)≤_
  rw [eq]
  exact K

theorem vanishing_input_projection_coefficients {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Q : Nat→Fin d→R) (QL : ∀ j,RealConverges (fun t=>Q t j) 0) :
    ∀ i,RealConverges (fun t=>projectionCoefficients (W t) (hW t) (Q t) i) 0 := by
  let c := projectionCoefficients W0 h0 (fun _=>0)
  have Z i : c i=0 := by
    apply independent_gram_trivial W0 h0 c
    unfold c projectionCoefficients
    rw [linearSolve_spec]
    intro j
    exact AwgnFieldProjection.dot_zero_right (W0 j)
  intro i
  have E := limit_projection_coefficients W W0 Q (fun _=>0) WL QL hW h0 i
  rwa [show projectionCoefficients W0 h0 (fun _=>0) i=0 from Z i] at E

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
