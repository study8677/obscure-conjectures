import AWGNSimplexDensityRateRoom
import AWGNTriangleMacroCompactTests

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 1600000 in
/-- Transport both the compact macro and the normalized heavy columns
from the triangle's own frame to the full moving row frame. -/
theorem physical_simplex_full_normalizer {m n r d h : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (A : Fin (h+1)→CentroidBlock m) (B : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B)
    (α lam : Nat→Fin (h+1)→R) (den w : Nat→R)
    (dp : ∀ t,0<den t) (wp : ∀ t,0<w t)
    (v : Fin (h+1)→Fin d→R) (vM y : Fin d→R) (l : Fin (h+1)→R)
    (lp : ∀ i,0<l i) (ll : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (lamP : ∀ t i,0<lam t i) (lm : finSum l=1) (lz : coordinates v l=(fun _=>0))
    (vm : ∃ j,vM j≠0) (vn : ∀ i,dot (W0 i) vM=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let hW := frame.2.2.2.2.2.2.2.1
    let P := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (U t)
    let F := fun t D=>orthogonalResidual (W t) (hW t) (Z t D)
    (∀ t i,α t i=lam t i*inv t (A i)/den t) →
    (∀ i j,RealConverges (fun t=>inv t (A i)*Z t (A i) j) (v i j)) →
    (∀ j,RealConverges (fun t=>inv t B*Z t B j) (y j)) →
    (∀ j,RealConverges (fun t=>w t*P t j) (vM j)) →
    (∀ i j,RealConverges (fun t=>inv t (A i)*F t (A i) j) (v i j)) ∧
    (∀ j,RealConverges (fun t=>inv t B*F t B j) (y j)) ∧
    (∀ j,RealConverges (fun t=>w t*coordinates (fun i=>F t (A i)) (α t) j) (vM j)) ∧
    (∀ i,RealConverges (fun t=>inv t (A i)/(w t*α t i)) 0) ∧
    (∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) ∧
    RealConverges (fun t=>1/(w t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i))))) 0 := by
  intro inv U hW P F de vl yL pL
  obtain ⟨L,all⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame
    p (fun i=>i) (fun i j h=>h) (fun i=>⟨p i,rfl⟩) hp hW U w vM vn pL
  have UC t : orthogonalResidual (W t) (hW t) (U t)=coordinates (fun i=>F t (A i)) (α t) := by
    unfold U
    rw [weighted_projection_residual_commute]
  have FL j : RealConverges (fun t=>w t*coordinates (fun i=>F t (A i)) (α t) j) (vM j) := by
    simpa only [UC] using L j
  have Fa i j : RealConverges (fun t=>inv t (A i)*F t (A i) j) (v i j) := all _ (ag i) _ (vl i) j
  have Fb j : RealConverges (fun t=>inv t B*F t B j) (y j) := all B bg y yL j
  have room := simplex_density_rate_room (fun t i=>F t (A i)) α lam (fun t i=>inv t (A i))
    (fun t i=>centroidRawProfile (Z t (A i))) s w den v vM l wp dp (fun _ _=>compact_weight_positive _ _)
    lp ll lamP lm lz vm de (fun _ _=>compact_weight_profile_mass _ _) Fa FL (fun i=>frame.1 _ (ag i))
  exact ⟨Fa,Fb,FL,room.2.2.1,room.2.2.2.1,room.2.2.2.2⟩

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
