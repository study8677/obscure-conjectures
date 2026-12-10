import AWGNRetunedPhysicalCompanionClosure
import AWGNProjectionVanishing

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem physical_moving_reference_packet {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→Fin d→R) (z : Fin d→R) (u : Nat→R)
    (zL : ∀ j,RealConverges (fun t=>u t*Z t j) (z j))
    (zn : ∀ i,dot (W0 i) z=0) :
    let E := fun t=>orthogonalResidual (W t) (hW t) (fun j=>u t*Z t j)
    (∀ t i,dot (E t) (W t i)=0) ∧
    (∀ j,RealConverges (fun t=>E t j) (z j)) := by
  intro E
  refine ⟨fun t i=>by rw [dot_comm];exact orthogonal_residual_spec _ _ _ _,fun j=>?_⟩
  have H := moving_residual_limit W W0 (fun t j=>u t*Z t j) z h0 WL zL zn j
  have Eq : (fun t=>movingResidual W (fun t j=>u t*Z t j) t j)=(fun t=>E t j) := by
    funext t
    rw [moving_residual_eq_registered _ _ t (hW t)]
  rwa [Eq] at H

theorem physical_normalized_centroid_reference {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (B : CentroidBlock m) (z : Fin d→R) :
    let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t B) 0
    let E := fun t=>orthogonalResidual (W t) (hW t) (fun j=>u t*Z t B j)
    (∀ j,RealConverges (fun t=>u t*Z t B j) (z j)) →
    (∀ i,dot (W0 i) z=0) →
    (∀ t,0<u t) ∧ (∀ t,u t*centroidRawProfile (Z t B)=1) ∧
    (∀ t i,dot (E t) (W t i)=0) ∧
    (∀ j,RealConverges (fun t=>E t j) (z j)) := by
  intro u E zL zn
  exact ⟨fun t=>compact_weight_positive _ _,fun t=>compact_weight_profile_mass _ _,
    physical_moving_reference_packet W W0 hW h0 WL (fun t=>Z t B) z u zL zn⟩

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
