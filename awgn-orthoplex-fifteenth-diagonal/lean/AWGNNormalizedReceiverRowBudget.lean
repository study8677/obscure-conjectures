import AWGNPhysicalAdjustedOwnPacket
import AWGNVanishingCompanionExteriorCoefficient

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem normalized_external_receiver_row_budget {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (C : CentroidBlock m) (cg : good C) (u : Nat→R) (F : R)
    (u0 : ∀ t,0≤u t) (F0 : 0≤F)
    (cap : ∀ t,u t*centroidRawProfile (Z t C)≤F) :
    ∀ t i,realAbs (projectionCoefficients (W t) (frame.2.2.2.2.2.2.2.1 t)
      (fun j=>u t*Z t C j) i)≤(2*Q*F)*(s t*centroidRawProfile (Z t (o i))) := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap0⟩ := frame
  intro t i
  let N := fun j=>centroidRawProfile (Z t (o j))
  let X := fun j=>u t*Z t C j
  let h := Q*s t*F
  have N0 j : 0≤N j := centroid_raw_profile_nonneg _
  have p j : realAbs (dot X (W t j))≤h*N j := by
    rw [dot_scale_left_real,site_abs_mul_nonnegative _ _ (u0 t)]
    have A := mul_le_mul_of_nonneg_left (xc t C cg j) (u0 t)
    have B := mul_le_mul_of_nonneg_left (cap t)
      (mul_nonneg (mul_nonneg Q0 (s0 t)) (N0 j))
    change u t*realAbs (dot (Z t C) (W t j))≤h*N j
    apply le_trans A
    dsimp [h]
    grind only
  have E := multiscale_solve_preserves_profile N (projectionCoefficients (W t) (hW t) X)
    (fun j=>dot X (W t j)) (axisDefect (W t)) (H*(s t*s t)) h
    (mul_nonneg H0 (mul_nonneg (s0 t) (s0 t))) (mul_nonneg (mul_nonneg Q0 (s0 t)) F0)
    N0 (sm t) (gc t) p (projection_as_gram_solve (W t) (hW t) X) i
  exact le_trans E (by dsimp [h,N];grind only)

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
