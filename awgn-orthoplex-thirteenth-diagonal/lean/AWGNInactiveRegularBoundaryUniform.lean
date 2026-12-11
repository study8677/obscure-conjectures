import AWGNInactiveRegularActualBoundaryTransfer
import AWGNBoundaryRelativeFinitePrefix
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel le_trans)

set_option maxHeartbeats 9800000 in
theorem physical_regular_boundary_uniform_from_owner_labels {m n d a k q : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ab : ∀ i j,A i≠B j)
    (s eps κ : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ε0 : ∀ t,0≤eps t) (εL : RealConverges eps 0)
    (F : Fin (q+1)→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (f : Fin (q+1)→Fin d→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (θ : Nat→Fin a→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (zL : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0) 0)
    (xInf : Fin d→R) (yInf : Fin k→Fin d→R) (L : R) (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L)
    (M : R) (M0 : 0≤M) (covers : ∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→centroidRawProfile (Z t (o i))≤M) :
    let hw := fr.2.2.2.2.2.2.2.1
    let oa := fun i=>virtualOwnerTag A (o i)
    let ob := fun i=>virtualOwnerTag B (o i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    let U := fun t=>coordinates (fun j=>Z t (A j)) (θ t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ j,RealConverges (fun t=>κ t*P t j) (xInf j)) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (yInf i j)) →
    (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) →
    (∀ i,RealConverges (fun t=>κ t*z t i*(K-dot (U t) (Z t (B i)))) (-(dot xInf (yInf i)))) ∧
    (∀ i,dot xInf (yInf i)≤0) ∧
    ∀ i,∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (κ t*(dot (U t) (Z t (F i))-
        dot (P t) (orthogonalResidual (W t) (hw t) (Z t (F i)))))≤
        e t*(κ t*(K-dot (U t) (Z t (F i))))+h t := by
  intro hw oa ob z U P x pL yL ox fx
  have get (i : Fin (q+1)) := physical_regular_boundary_from_owner_labels W W0 WL Z o good
    A B ag bg ab s eps κ K H Q S G fr sp sL ε0 εL (F i) (fg i) (fa i) (f i) (fl i)
    θ θ0 θ1 zL xInf yInf L κ0 κL M M0 covers pL yL ox fx
  obtain ⟨J,Lj,po,_⟩ := get 0
  refine ⟨fun i=>scaled_boundary_limit_extend_prefix _ _ J (Lj i),po,?_⟩
  intro i
  obtain ⟨J,_,_,hr⟩ := get i
  exact scaled_boundary_error_extend_prefix (fun t=>dot (U t) (Z t (F i)))
    (fun t=>dot (P t) (orthogonalResidual (W t) (hw t) (Z t (F i)))) κ K J hr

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
