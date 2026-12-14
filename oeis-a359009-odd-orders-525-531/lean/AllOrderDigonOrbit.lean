import AllOrderDigonAllFaces

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem digon_rotational_stabilizer_trivial_given_arrangement
    (L : List Carrier) (M : List (Point R)) (p : Point R) (hp : away L p)
    (insideDrawn : ∀ a,a∈L→∃ q,drawn L q∧insideCarrier a q)
    (outsideDrawn : ∀ a,a∈L→∃ q,drawn L q∧outsideCarrier a q)
    (oneCentered : ∀ a b : Carrier,a∈L→b∈L→a.center=⟨0,0⟩→b.center=⟨0,0⟩→a=b)
    (u v w : Point R) (hu : RotationOf L M u) (hv : RotationOf L M v) (hw : RotationOf L M w)
    (vn : v≠Point.one) (wn : w≠Point.one) (vw : v≠w)
    (stable : ∀ x,ConnectedComponent (away L) p (turn u x)↔ConnectedComponent (away L) p x)
    (digon : twoBoundaryEdges (regularBoundary L M p)) : u=Point.one := by
  classical
  have bounded : ¬ unbounded (ConnectedComponent (away L) p) :=
    no_unbounded_digon_given_arrangement L M p hp insideDrawn outsideDrawn oneCentered
      v w hv hw vn wn vw digon
  obtain ⟨B,H⟩ : ∃ B : R,∀ q,ConnectedComponent (away L) p q→-B<q.x∧q.x<B∧-B<q.y∧q.y<B :=
    Classical.byContradiction bounded
  exact bounded_digon_rotational_stabilizer_trivial_given_arrangement L M p hp insideDrawn oneCentered
    u v w hu hv hw vn wn vw stable digon ⟨B,H⟩

theorem RotationOf.compose {L M u v} (U : RotationOf L M u) (V : RotationOf L M v) :
    RotationOf L M (turn u v) := by
  refine ⟨by rw [norm_turn_unit u v U.unit,V.unit],?_,?_⟩
  · intro a
    have E : a.turn (turn u v)=(a.turn v).turn u := by
      apply Carrier.ext_fields
      · exact (turn_assoc _ _ _).symm
      · rfl
    rw [E,U.circles,V.circles]
  · intro p
    rw [← turn_assoc,U.marks,V.marks]

theorem digon_rotation_images_injective_given_arrangement
    (L : List Carrier) (M : List (Point R)) (p : Point R) (hp : away L p)
    (insideDrawn : ∀ a,a∈L→∃ q,drawn L q∧insideCarrier a q)
    (outsideDrawn : ∀ a,a∈L→∃ q,drawn L q∧outsideCarrier a q)
    (oneCentered : ∀ a b : Carrier,a∈L→b∈L→a.center=⟨0,0⟩→b.center=⟨0,0⟩→a=b)
    (v w : Point R) (hv : RotationOf L M v) (hw : RotationOf L M w)
    (vn : v≠Point.one) (wn : w≠Point.one) (vw : v≠w)
    (digon : twoBoundaryEdges (regularBoundary L M p)) :
    Function.Injective (fun u : {u : Point R // RotationOf L M u} =>
      ConnectedComponent (away L) (turn u.val p)) := by
  intro x y E
  have yP : away L (turn y.val p) := (y.property.away_iff p).mpr hp
  have c : ConnectedComponent (away L) (turn y.val p) (turn y.val p) := component_own_point _ _ yP
  have D : ConnectedComponent (away L) (turn x.val p) (turn y.val p) := by
    change ConnectedComponent (away L) (turn x.val p)=ConnectedComponent (away L) (turn y.val p) at E
    rwa [E]
  have moved := turn_component_forward (away L) (conj x.val) x.property.reverse.unit
    x.property.reverse.away_iff _ _ D
  rw [turn_undo x.val p x.property.unit,turn_assoc] at moved
  let z := turn (conj x.val) y.val
  have hz : RotationOf L M z := x.property.reverse.compose y.property
  have stable := stable_component_if_anchor_connected _ z hz.unit hz.away_iff p moved
  have I := digon_rotational_stabilizer_trivial_given_arrangement L M p hp insideDrawn outsideDrawn
    oneCentered z v w hz hv hw vn wn vw stable digon
  have A := congrArg (turn x.val) I
  change turn x.val (turn (conj x.val) y.val)=turn x.val Point.one at A
  rw [turn_surj x.val y.val x.property.unit] at A
  have t : turn x.val Point.one=x.val := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.one]
  rw [t] at A
  exact Subtype.ext A.symm

#print axioms digon_rotational_stabilizer_trivial_given_arrangement
#print axioms digon_rotation_images_injective_given_arrangement
end A359AllOrder
