import AllOrderDigonAllFaces
import AllOrderDigonPolygon

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem thirdIndex1155 (i j : Fin 1155) : ∃ k : Fin 1155, i≠k ∧ j≠k := by
  by_cases i0 : i=0
  · by_cases j1 : j=1
    · exact ⟨2,by rw [i0];decide,by rw [j1];decide⟩
    · exact ⟨1,by rw [i0];decide,j1⟩
  · by_cases j0 : j=0
    · by_cases i1 : i=1
      · exact ⟨2,by rw [i1];decide,by rw [j0];decide⟩
      · exact ⟨1,i1,by rw [j0];decide⟩
    · exact ⟨0,i0,j0⟩

theorem inside_outside_drawn1155 (P : Polygon 1155) (a : Carrier) (am : a∈P.carriers) :
    (∃ q,drawn P.carriers q ∧ insideCarrier a q) ∧
    (∃ q,drawn P.carriers q ∧ outsideCarrier a q) := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff a).mp am
  obtain ⟨k,ik,jk⟩ := thirdIndex1155 i j
  have ne₁ := fun e => ij (P.vert_injective e)
  have ne₂ := fun e => ik (P.vert_injective e)
  have ne₃ := fun e => jk (P.vert_injective e)
  obtain ⟨⟨p,pb,pa⟩,⟨q,qb,qa⟩⟩ :=
    diameter_of_third_vertex_crosses (P.vert i) (P.vert j) (P.vert k)
      (P.vert_unit i) (P.vert_unit j) (P.vert_unit k) ne₁ ne₂ ne₃
  have bm : P.chord i k ik∈P.carriers := (P.carriers_iff _).mpr ⟨i,k,ik,rfl⟩
  exact ⟨⟨p,⟨P.chord i k ik,bm,pb⟩,pa⟩,⟨q,⟨P.chord i k ik,bm,qb⟩,qa⟩⟩

theorem frontier_on_distinct_two_supports1155 (P : Polygon 1155) (w : Point R)
    (wa : away P.carriers w) (two : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ (A B : Carrier) (E F : PlaneSet), A∈P.carriers ∧ B∈P.carriers ∧ A≠B ∧
      boundaryEdgeOf (regularBoundary P.carriers P.marks w) E ∧
      boundaryEdgeOf (regularBoundary P.carriers P.marks w) F ∧
      (∀ z,E z→A.has z) ∧ (∀ z,F z→B.has z) ∧
      (∀ z,onFrontier (ConnectedComponent (away P.carriers) w) z→A.has z∨B.has z) := by
  obtain ⟨E,F,_,EE,FF,all⟩ := two
  obtain ⟨A,aM,Ea,_,_,_⟩ := edge_has_unique_carrier P.carriers P.marks w E EE
  obtain ⟨B,bM,Fb,_,_,_⟩ := edge_has_unique_carrier P.carriers P.marks w F FF
  let L := P.carriers
  let M := P.marks
  let G := ConnectedComponent (away L) w
  have front (z : Point R) (h : onFrontier G z) : A.has z∨B.has z := by
    have openU : BoxOpenIn (fun _=>True) (fun p=>¬(A.has p∨B.has p)) := by
      intro y _ ny
      obtain ⟨u,up,U⟩ := circle_complement_open A y trivial (fun on=>ny (Or.inl on))
      obtain ⟨v,vp,V⟩ := circle_complement_open B y trivial (fun on=>ny (Or.inr on))
      obtain ⟨s,sp,su,sv⟩ := radius_refine u v up vp
      exact ⟨s,sp,fun q _ near hit=>hit.elim (U q trivial (by unfold Near at *;grind))
        (V q trivial (by unfold Near at *;grind))⟩
    apply closed_contains_frontier _ _ _ (circle_face_dense_regular L M w) openU ?_ z h
    intro y reg hf
    let H := ConnectedComponent (regularBoundary L M w) y
    have access : regularBoundary L M w y := ⟨reg,hf⟩
    have edge : boundaryEdgeOf (regularBoundary L M w) H := ⟨y,access,fun _=>Iff.rfl⟩
    have hy : H y := component_own_point _ _ access
    exact (all H edge).elim (fun e=>Or.inl (Ea _ (e ▸ hy))) (fun e=>Or.inr (Fb _ (e ▸ hy)))
  have distinct : A≠B := by
    intro eq
    have C := inside_outside_drawn1155 P A aM
    exact single_carrier_impossible L w wa A aM C.1 C.2
      (fun z hz=>(front z hz).elim id (fun s=>eq.symm ▸ s))
  exact ⟨A,B,E,F,aM,bM,distinct,EE,FF,Ea,Fb,front⟩

#print axioms frontier_on_distinct_two_supports1155
end A359AllOrder
