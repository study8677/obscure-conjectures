import AWGNRegularSupportWeightExtension
import AWGNMaskedWeightedCoefficientBridge
import AWGNEighthPairSingletonOwnerMaps

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent)

set_option maxHeartbeats 5700000 in
theorem virtual_coefficients_restrict_active_labels {m n d k a b : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (src : Fin k→CentroidBlock m)
    (inj : Function.Injective src) (A : Fin a→Fin k) (B : Fin b→Fin k)
    (Ai : Function.Injective A) (partition : ∀ j,(∃ u,j=A u) ∨ ∃ v,j=B v)
    (_dis : ∀ u v,A u≠B v) (s eps : Nat→R) (η θ : Nat→Fin k→R)
    (mask : ∀ t j,(∀ i,A i≠j)→η t j=0)
    (ref : ∀ t i,θ t (A i)=η t (A i)) :
    let oa := fun i=>virtualOwnerTag (fun j=>src (A j)) (o i)
    let ob := fun i=>virtualOwnerTag (fun j=>src (B j)) (o i)
    let owner := fun i=>virtualOwnerTag src (o i)
    let ρ := mixedOwnerRadius owner s θ
    let U := fun t=>coordinates (fun j=>Z t (src j)) (η t)
    let Ua := fun t=>coordinates (fun j=>Z t (src (A j))) (fun j=>η t (A j))
    let x := fun t=>projectionCoefficients (W t) (hw t) (Ua t)
    (∀ t i,realAbs (projectionCoefficients (W t) (hw t) (U t) i)≤eps t*ρ t i) →
    ((∀ t,Ua t=U t) ∧
      (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(η t (A j)/s t)) ∧
      (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t)) := by
  classical
  intro oa ob owner ρ U Ua x coeff
  have eu t : Ua t=U t := by
    have E : η t=extendRegularWeight A (fun j=>η t (A j)) := by
      funext i
      by_cases H : ∃ j,i=A j
      · obtain ⟨j,rfl⟩ := H
        exact (extend_regular_weight_at_active A Ai (fun j=>η t (A j)) j).symm
      · have M : ∀ j,A j≠i := fun j e=>H ⟨j,e.symm⟩
        rw [mask t i M,extend_regular_weight_at_inactive A _ _ M]
    have L := extend_regular_weight_coordinates A (fun j=>η t (A j)) (fun j=>Z t (src j))
    rw [←E] at L
    exact L.symm
  refine ⟨eu,?_,?_⟩
  · intro t i j _ H
    have y : o i=src (A j) := virtual_owner_some_label (fun j=>src (A j)) _ j H
    have O := virtual_owner_tag_exact src inj (o i) (A j) y
    have L := coeff t i
    change realAbs (projectionCoefficients (W t) (hw t) (U t) i)≤eps t*(mixedOwnerRadius owner s θ t i) at L
    change realAbs (projectionCoefficients (W t) (hw t) (Ua t) i)≤_
    rw [eu]
    simpa only [mixedOwnerRadius,owner,O,ref] using L
  · intro t i hb ha
    have H j : o i≠src j := by
      rcases partition j with ⟨u,rfl⟩|⟨v,rfl⟩
      · exact virtual_owner_none_outside _ _ ha u
      · exact virtual_owner_none_outside _ _ hb v
    have B := virtual_owner_tag_eq_none src (o i) H
    have L := coeff t i
    change realAbs (projectionCoefficients (W t) (hw t) (U t) i)≤eps t*(mixedOwnerRadius owner s θ t i) at L
    change realAbs (projectionCoefficients (W t) (hw t) (Ua t) i)≤_
    rw [eu]
    simpa only [mixedOwnerRadius,owner,B,Lean.Grind.Semiring.mul_one] using L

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
