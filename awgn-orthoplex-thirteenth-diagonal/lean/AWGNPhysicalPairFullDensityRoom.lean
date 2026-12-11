import AWGNPhysicalDualPairNormalizer
import AWGNPairNormalizedDensityRoom
import AWGNHarmonicOppositeDifference
import AWGNInteriorPrimaryRateRoom
import AWGNFourInteriorUnionFrame
import AWGNDualMacroProfileReciprocal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 2200000 in
set_option maxHeartbeats 2200000 in
/-- A single pair's exact own-frame balance supplies a stable difference
column after projection onto all owner rows. Its correction room and
reciprocal profile are controlled even with very unequal source rates. -/
theorem physical_opposite_pair_full_density_room {m n r d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i))
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (α : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (αm : ∀ t,finSum (α t)=1)
    (w : Nat→R) (wp : ∀ t,0<w t)
    (v : Fin 2→Fin d→R) (vM : Fin d→R) (vm : ∃ j,vM j≠0)
    (vn : ∀ i,dot (W0 i) vM=0) (c : R) (cp : 0<c)
    (opp : ∀ j,v 1 j= -(c*v 0 j)) (ep : 0<dot (v 0) (v 0))
    (E : Nat→Fin d→R) (el : ∀ j,RealConverges (fun t=>E t j) (v 0 j)) :
    let inv := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let hW := frame.2.2.2.2.2.2.2.1
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let F := fun t i=>orthogonalResidual (W t) (hW t) (Z t (A i))
    (∀ i j,RealConverges (fun t=>inv t i*Z t (A i) j) (v i j)) →
    (∀ j,RealConverges (fun t=>w t*P t j) (vM j)) →
    (∀ t,dot (E t) (P t)=0) →
    (∀ j,RealConverges (fun t=>w t*coordinates (F t) (α t) j) (vM j)) ∧
    (∀ i j,RealConverges (fun t=>inv t i*F t i j) (v i j)) ∧
    (∀ i,RealConverges (fun t=>inv t i/(w t*α t i)) 0) ∧
    (∀ D,good D→∀ y : Fin d→R,
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (y j))→
      ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*
        orthogonalResidual (W t) (hW t) (Z t D) j) (y j)) := by
  intro inv U hW P F vl pm z
  let O := fun t i=>orthogonalResidual (fun j=>W t (p j)) (hp t) (Z t (A i))
  obtain ⟨PL,FL⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame
    p (fun i=>i) (fun i j h=>h) (fun i=>⟨p i,rfl⟩) hp hW U w vM vn pm
  have pi := independent_pullback_indices_injective (W 0) p (hp 0)
  obtain ⟨_,OL⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame
    p p pi (fun i=>⟨i,rfl⟩) hp hp U w vM vn pm
  have inv0 t i : 0<inv t i := compact_weight_positive _ _
  have oL i j : RealConverges (fun t=>inv t i*O t i j) (v i j) := OL _ (ag i) _ (vl i) j
  have fL i j : RealConverges (fun t=>inv t i*F t i j) (v i j) := FL _ (ag i) _ (vl i) j
  have PP t : P t=coordinates (O t) (α t) := by
    unfold P U
    rw [weighted_projection_residual_commute]
  have pL j : RealConverges (fun t=>w t*coordinates (F t) (α t) j) (vM j) := by
    have S t : orthogonalResidual (W t) (hW t) (U t)=coordinates (F t) (α t) := by
      unfold U
      rw [weighted_projection_residual_commute]
    simpa only [S] using PL j
  have αsum t : α t 0+α t 1=1 := by
    have J := αm t
    rwa [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at J
  have loose := opposite_balanced_macro_little_o (fun t=>O t 0) (fun t=>O t 1) P E
    (fun t=>inv t 0) (fun t=>inv t 1) (fun t=>α t 0) (fun t=>α t 1) (v 0) (v 1) (v 0)
    c cp opp ep (oL 0) (oL 1) el (fun t=>le_of_lt (αp t 0)) (fun t=>le_of_lt (αp t 1))
    αsum (fun t j=>by rw [PP];unfold coordinates;rw [AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero];rfl) z
  obtain ⟨j,jm⟩ := vm
  have invRate i : RealConverges (fun t=>inv t i/w t) 0 := by
    refine Fin.cases ?_ (fun l=>?_) i
    · exact vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>inv t 0) w _ jm wp (loose.1 j) (pm j)
    · have E : l.succ=(1:Fin 2) := Fin.ext (by change l.val+1=1;have T:=l.isLt;omega)
      rw [E]
      exact vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>inv t 1) w _ jm wp (loose.2 j) (pm j)
  let h := fun t i=>dot (E t) (O t i)
  have hL i : RealConverges (fun t=>inv t i*h t i) (dot (v 0) (v i)) := by
    have J := limit_dot _ _ _ _ el (oL i)
    have Eq : (fun t=>dot (E t) (fun j=>inv t i*O t i j))=(fun t=>inv t i*h t i) := by
      funext t;dsimp [h];rw [dot_scale_right_real]
    rwa [Eq] at J
  have qN : dot (v 0) (v 1)<0 := by
    have E : v 1=(fun j=>(-c)*v 0 j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_right_real]
    have J := mul_pos cp ep
    grind only
  have B t : α t 0*h t 0+α t 1*h t 1=0 := by
    have H := z t
    rw [PP,dot_two_coordinate_mix] at H
    exact H
  obtain ⟨Ra,Rb⟩ := primary_weights_leave_normalized_ray_room (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>h t 0) (fun t=>h t 1) w (fun t=>inv t 0) (fun t=>inv t 1) _ _
    ep qN (fun t=>αp t 0) (fun t=>αp t 1) wp (invRate 0) (invRate 1) (hL 0) (hL 1)
    αsum ⟨0,fun t _=>B t⟩
  refine ⟨pL,fL,fun i=>?_,?_⟩
  · refine Fin.cases Ra (fun l=>?_) i
    have E : l.succ=(1:Fin 2) := Fin.ext (by have L:=l.isLt;change l.val+1=1;omega)
    rwa [E]
  · intro D dg Y L j
    exact FL D dg Y L j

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
