import LocalSidePatches1155
import TwoSupports1155
import OddRegularNoTangencies
import OddDualAnchorGrid

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

theorem no_transverse_third_on_lone_front1155 (L : List Carrier) (w p : Point R)
    (A B C : Carrier) (am : A∈L) (cm : C∈L)
    (pa : A.has p) (pb : ¬B.has p) (pc : C.has p)
    (cross : (C.center.sub A.center).dot (perp (p.sub C.center))≠0)
    (hp : onFrontier (ConnectedComponent (away L) w) p)
    (cover : ∀ z,onFrontier (ConnectedComponent (away L) w) z→A.has z∨B.has z) : False := by
  let F := ConnectedComponent (away L) w
  obtain ⟨e,ep,E⟩ := circle_complement_open B p trivial pb
  obtain ⟨S,T,d,dp,sc,tc,slow,thigh,sl,th⟩ := circle_local_connected_patches1155 A p pa e ep
  obtain ⟨⟨x,xnear,xc,xlow⟩,⟨y,ynear,yc,yhigh⟩⟩ :=
    transverse_circle_locally_both_sides A C p d dp pa pc cross
  have XL : A.power x<0 := by unfold insideCarrier at xlow;unfold Carrier.power circlePower;grind only
  have YH : 0<A.power y := by unfold outsideCarrier at yhigh;unfold Carrier.power circlePower;grind only
  obtain ⟨z,zF,znear⟩ := hp.1 d dp
  have hO : BoxOpenIn (fun _=>True) F := component_set_open _ (graph_complement_open L) w
  have nz : A.power z≠0 := fun zero => in_component_in_set zF ⟨A,am,zero⟩
  have negative (q : Point R) (qcl : BoxClosure F q) (qn : ¬F q) : ¬S q := by
    intro sq
    have K := slow q sq
    exact (cover q ⟨qcl,qn⟩).elim
      (fun h=>by change A.power q=0 at h;grind only) (E q trivial K.1)
  have positive (q : Point R) (qcl : BoxClosure F q) (qn : ¬F q) : ¬T q := by
    intro tq
    have K := thigh q tq
    exact (cover q ⟨qcl,qn⟩).elim
      (fun h=>by change A.power q=0 at h;grind only) (E q trivial K.1)
  by_cases t : A.power z<0
  · have K := contained_component_of_frontier_disjoint F S hO negative z x zF
      ⟨S,sc,(fun _ h=>h),sl z znear t,sl x xnear XL⟩
    exact in_component_in_set K ⟨C,cm,xc⟩
  · have t' : 0<A.power z := by grind only
    have K := contained_component_of_frontier_disjoint F T hO positive z y zF
      ⟨T,tc,(fun _ h=>h),th z znear t',th y ynear YH⟩
    exact in_component_in_set K ⟨C,cm,yc⟩


theorem marks_have_two_supports1155 (P : Polygon 1155) (p : Point R) (pm : p∈P.marks) :
    ∃ A B : Carrier,A∈P.carriers ∧ B∈P.carriers ∧ A≠B ∧ A.has p ∧ B.has p := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp pm
  obtain ⟨j,ij0,_⟩ := thirdIndex1155 i i
  obtain ⟨k,ik0,jk⟩ := thirdIndex1155 i j
  let A := P.chord i j ij0
  let B := P.chord i k ik0
  have am : A∈P.carriers := (P.carriers_iff _).mpr ⟨i,j,ij0,rfl⟩
  have bm : B∈P.carriers := (P.carriers_iff _).mpr ⟨i,k,ik0,rfl⟩
  have ar : A.has (P.corner i) := diameterCarrier_at_endpoint _ _ _
  have br : B.has (P.corner i) := diameterCarrier_at_endpoint _ _ _
  exact ⟨A,B,am,bm,(fun eq=>jk (P.chords_at_same_anchor_inj i j k ij0 ik0 eq)),ar,br⟩

theorem lone_front_regular1155 (P : Polygon 1155) (w p : Point R) (A B : Carrier)
    (am : A∈P.carriers) (pa : A.has p) (pb : ¬B.has p)
    (hp : onFrontier (ConnectedComponent (away P.carriers) w) p)
    (cover : ∀ z,onFrontier (ConnectedComponent (away P.carriers) w) z→A.has z∨B.has z) :
    regular P.carriers P.marks p := by
  classical
  have one (C : Carrier) (cm : C∈P.carriers) (cp : C.has p) : C=A := by
    by_cases eq : C=A
    · exact eq
    · have H := P.odd_carriers_transverse (by decide) A C am cm (Ne.symm eq) p pa cp
      have e : (C.center.sub A.center).dot (perp (p.sub C.center))=
          -tangencyDet (p.sub A.center) (p.sub C.center) := by
        unfold tangencyDet
        simp only [perp,Point.dot,Point.sub]
        grind only
      have K : (C.center.sub A.center).dot (perp (p.sub C.center))≠0 := by
        rw [e]
        grind only
      exact False.elim (no_transverse_third_on_lone_front1155 _ _ _ A B C am cm pa pb cp K hp cover)
  refine ⟨?_,A,am,pa,one⟩
  intro pm
  obtain ⟨C,D,cm,dm,cd,cp,dp⟩ := marks_have_two_supports1155 P p pm
  exact cd ((one C cm cp).trans (one D dm dp).symm)

#print axioms lone_front_regular1155
end A359AllOrder
