import WholeEdges1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

def EndpointProvider1155 (P : Polygon 1155) : Prop :=
  ∀ (A : Carrier) (p : Point R), A∈P.carriers→regular P.carriers P.marks p→A.has p→
    let E := ConnectedComponent (regular P.carriers P.marks) p
    ∃ x y,x≠y ∧ A.has x ∧ A.has y ∧
      ¬regular P.carriers P.marks x ∧ ¬regular P.carriers P.marks y ∧ BoxClosure E x ∧ BoxClosure E y

theorem carrier_common_corners_complete1155 (A B : Carrier) (ne : A≠B)
    (x y : Point R) (xy : x≠y) (xa : A.has x) (xb : B.has x) (ya : A.has y) (yb : B.has y) :
    ∀ z,A.has z→B.has z→z=x∨z=y := by
  have D : A.center≠B.center∨A.rsq≠B.rsq := by
    by_cases e : A.center=B.center
    · exact Or.inr (fun f=>ne (Carrier.ext_fields e f))
    · exact Or.inl e
  obtain ⟨z,H⟩ := circle_intersection_at_most_two A.center B.center x A.rsq B.rsq D xa xb
  have e := (H y ya yb).resolve_left (Ne.symm xy)
  intro q qa qb
  simpa only [←e] using H q qa qb

theorem closure_of_regular_edge_on_face_front1155 (L : List Carrier)
    (F E : PlaneSet) (w : Point R) (A : Carrier) (am : A∈L)
    (eq : F=ConnectedComponent (away L) w)
    (F0 : ∀ z,E z→onFrontier F z)
    (x : Point R) (xa : A.has x) (xE : BoxClosure E x) : onFrontier F x := by
  refine ⟨?_,?_⟩
  · intro ε ep
    obtain ⟨z,ze,zn⟩ := xE (ε/2) (by grind only)
    obtain ⟨q,qf,qn⟩ := (F0 z ze).1 (ε/2) (by grind only)
    exact ⟨q,qf,by unfold Near at *;grind only⟩
  · intro g
    have q : ConnectedComponent (away L) w x := eq ▸ g
    exact in_component_in_set q ⟨A,am,xa⟩

theorem any_digon_has_two_shared_corners1155 (P : Polygon 1155) (endpoint : EndpointProvider1155 P)
    (w : Point R) (wa : away P.carriers w)
    (two : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ (A B : Carrier) (p q x y : Point R), A∈P.carriers ∧ B∈P.carriers ∧ A≠B ∧
      regular P.carriers P.marks p ∧ regular P.carriers P.marks q ∧
      A.has p ∧ B.has q ∧ x≠y ∧ A.has x ∧ A.has y ∧ B.has x ∧ B.has y ∧
      (let E := ConnectedComponent (regular P.carriers P.marks) p
       let G := ConnectedComponent (regular P.carriers P.marks) q
       BoxClosure E x ∧ BoxClosure E y ∧ BoxClosure G x ∧ BoxClosure G y ∧
       (∀ z,E z→onFrontier (ConnectedComponent (away P.carriers) w) z) ∧
       (∀ z,G z→onFrontier (ConnectedComponent (away P.carriers) w) z)) := by
  obtain ⟨A,B,E,G,am,bm,ab,Ec,Gc,EA,GB,F⟩ := frontier_on_distinct_two_supports1155 P w wa two
  obtain ⟨p,pB,pEq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ E Ec
  obtain ⟨q,qB,qEq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ G Gc
  have pa : A.has p := EA p (pEq.symm ▸ component_own_point _ _ pB.1)
  have qb : B.has q := GB q (qEq.symm ▸ component_own_point _ _ qB.1)
  obtain ⟨x,y,xy,xa,ya,xs,ys,xe,ye⟩ := endpoint A p am pB.1 pa
  obtain ⟨u,v,uv,ub,vb,us,vs,ug,vg⟩ := endpoint B q bm qB.1 qb
  have fE (z : Point R) (hz : ConnectedComponent (regular P.carriers P.marks) p z) :
      onFrontier (ConnectedComponent (away P.carriers) w) z :=
    regular_component_stays_front1155 _ _ _ _ _ hz pB.2
  have fG (z : Point R) (hz : ConnectedComponent (regular P.carriers P.marks) q z) :
      onFrontier (ConnectedComponent (away P.carriers) w) z :=
    regular_component_stays_front1155 _ _ _ _ _ hz qB.2
  have getB (x : Point R) (xa : A.has x) (xs : ¬regular P.carriers P.marks x)
      (xe : BoxClosure (ConnectedComponent (regular P.carriers P.marks) p) x) : B.has x := by
    apply Classical.byContradiction
    intro Bx
    have f := closure_of_regular_edge_on_face_front1155 _ _ _ w A am rfl fE x xa xe
    exact xs (lone_front_regular1155 P w x A B am xa Bx f F)
  have getA (x : Point R) (xb : B.has x) (xs : ¬regular P.carriers P.marks x)
      (xg : BoxClosure (ConnectedComponent (regular P.carriers P.marks) q) x) : A.has x := by
    apply Classical.byContradiction
    intro Ax
    have f := closure_of_regular_edge_on_face_front1155 _ _ _ w B bm rfl fG x xb xg
    exact xs (lone_front_regular1155 P w x B A bm xb Ax f (fun z hz=>(F z hz).symm))
  have xb := getB x xa xs xe
  have yb := getB y ya ys ye
  have ua := getA u ub us ug
  have va := getA v vb vs vg
  have all := carrier_common_corners_complete1155 A B ab x y xy xa xb ya yb
  refine ⟨A,B,p,q,x,y,am,bm,ab,pB.1,qB.1,pa,qb,xy,xa,ya,xb,yb,xe,ye,?_,?_,fE,fG⟩
  · rcases all u ua ub with h|h
    · exact h ▸ ug
    · exact ((all v va vb).resolve_right (fun z=>uv (h.trans z.symm))) ▸ vg
  · rcases all u ua ub with h|h
    · exact ((all v va vb).resolve_left (fun z=>uv (h.trans z.symm))) ▸ vg
    · exact h ▸ ug

#print axioms any_digon_has_two_shared_corners1155
end A359AllOrder
