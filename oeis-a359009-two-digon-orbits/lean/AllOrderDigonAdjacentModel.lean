import AllOrderDigonAdjacentActual

import AllOrderDigonTwoOrbits
namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem OrderedPhase.adjacent_local_undo {m : Nat} (P : OrderedPhase m) (p : Point R) :
    adjacentLocal P (P.adjacentOffset.add p)=p := by
  apply point_ext_rc <;> grind [adjacentLocal,OrderedPhase.adjacentOffset,Point.add,Point.sub]

theorem OrderedPhase.adjacent_shift_undo {m : Nat} (P : OrderedPhase m) (p : Point R) :
    (P.adjacentOffset.add p).add P.adjacentShift=p := by
  apply point_ext_rc <;> grind [OrderedPhase.adjacentOffset,OrderedPhase.adjacentShift,Point.add]

theorem OrderedPhase.seedSide_shift {m : Nat} (P : OrderedPhase m) (hm : 0<m) (flip : Bool) :
    (P.seedSide hm flip).translate P.adjacentShift =
      (if flip then originLower P.adjacentA P.adjacentB (P.adjacent_params hm).1
        else originUpper P.adjacentA P.adjacentB (P.adjacent_params hm).1) := by
  cases flip
  · apply Carrier.ext_fields
    · apply point_ext_rc <;> grind [OrderedPhase.seedSide,Carrier.translate,originUpper,
        OrderedPhase.adjacentOffset,OrderedPhase.adjacentShift,Point.add]
    · rfl
  · apply Carrier.ext_fields
    · apply point_ext_rc <;> grind [OrderedPhase.seedSide,Carrier.translate,originLower,
        OrderedPhase.adjacentOffset,OrderedPhase.adjacentShift,Point.add]
    · rfl

theorem Polygon.mark_norm_four {n : Nat} (P : Polygon n) (p : Point R) (h : p∈P.marks) :
    p.normSq=4 := by
  obtain ⟨k,e⟩ := List.mem_ofFn.mp h
  have u := P.vert_unit k
  have Q : (P.corner k).normSq=4*(P.vert k).normSq := by
    unfold Polygon.corner
    dsimp [scale,Point.normSq]
    grind
  rw [e,u] at Q
  grind

theorem OrderedPhase.adjacent_lens_in_shifted_list {m : Nat} (P : OrderedPhase m) (hm : 0<m) :
    OriginLensArrangement (translateList P.adjacentShift P.asPolygon.carriers)
      (translateMarks P.adjacentShift P.asPolygon.marks) P.adjacentA P.adjacentB (P.adjacent_params hm).1 := by
  obtain ⟨ha,hb,_,Q⟩ := P.adjacent_params hm
  have up := P.seedSide_shift hm false
  have dn := P.seedSide_shift hm true
  change (P.seedSide hm false).translate P.adjacentShift=originUpper P.adjacentA P.adjacentB (P.adjacent_params hm).1 at up
  change (P.seedSide hm true).translate P.adjacentShift=originLower P.adjacentA P.adjacentB (P.adjacent_params hm).1 at dn
  refine ⟨hb,?_,?_,?_,?_⟩
  · rw [←up]
    exact List.mem_map.mpr ⟨P.seedSide hm false,P.seedSide_mem hm false,rfl⟩
  · rw [←dn]
    exact List.mem_map.mpr ⟨P.seedSide hm true,P.seedSide_mem hm true,rfl⟩
  · intro p cl _ htip pm
    obtain ⟨q,qm,e⟩ := List.mem_map.mp pm
    have eq : q=P.adjacentOffset.add p := by
      rw [←e]
      apply point_ext_rc <;> grind [OrderedPhase.adjacentOffset,OrderedPhase.adjacentShift,Point.add]
    have ne := translated_lens_strictly_inside_outer P.adjacentA P.adjacentB ha
      (P.adjacent_constants hm).2.2.2.2.2 p cl htip
    have map : (⟨2-2*P.adjacentA,0⟩ : Point R)=P.adjacentOffset := by
      apply point_ext_rc
      · change 2-2*P.adjacentA=P.adjacentTip
        grind
      · rfl
    rw [map,←eq] at ne
    have n := P.asPolygon.mark_norm_four q qm
    grind
  · intro D dm du dd p cl not0 notTip dp
    obtain ⟨C,cm,rfl⟩ := List.mem_map.mp dm
    have a : C≠P.seedSide hm false := by
      intro e
      rw [e,up] at du
      exact du rfl
    have b : C≠P.seedSide hm true := by
      intro e
      rw [e,dn] at dd
      exact dd rfl
    let z := P.adjacentOffset.add p
    have good : adjacentClean P z := by
      unfold adjacentClean
      change originClosed _ _ (adjacentLocal P (P.adjacentOffset.add p))∧_
      rw [P.adjacent_local_undo]
      exact ⟨cl,not0,notTip⟩
    have no := P.analytic_adjacent_clearance hm C cm a b z good
    apply no
    unfold Carrier.has at *
    have e := C.translate_power P.adjacentShift z
    change _ = _ at e
    change (C.translate P.adjacentShift).power ((P.adjacentOffset.add p).add P.adjacentShift)=C.power z at e
    rw [P.adjacent_shift_undo] at e
    exact e.symm.trans dp

theorem OrderedPhase.has_adjacent_digon_not_origin {m : Nat} (P : OrderedPhase m) (hm : 1<m) :
    ∃ A,P.asPolygon.digonFace A∧¬onFrontier A ⟨0,0⟩ := by
  have hmp : 0<m := by omega
  let L := P.asPolygon.carriers
  let M := P.asPolygon.marks
  let v := P.adjacentShift
  let p : Point R := ⟨P.adjacentTip+P.adjacentA,0⟩
  let q : Point R := ⟨P.adjacentA,0⟩
  have H := P.adjacent_lens_in_shifted_list hmp
  have eq : p.add v=q := by
    apply point_ext_rc <;> grind [OrderedPhase.adjacentShift,Point.add]
  have inside : originInside P.adjacentA P.adjacentB q :=
    origin_anchor_inside _ _ (P.adjacent_params hmp).1
  have qa := origin_inside_away H q inside
  have pa : away L p := by
    have T : away (translateList v L) (p.add v) := by rwa [eq]
    exact fun d=>T ((translated_drawn_iff v L p).mpr d)
  have two := origin_lens_has_two_edges H
  have dig : twoBoundaryEdges (regularBoundary L M p) := by
    apply (translated_two_edges_iff v L M p).mp
    rw [eq]
    exact two
  refine ⟨ConnectedComponent (away L) p,⟨p,pa,rfl,dig⟩,?_⟩
  intro f
  have T := ((translateIso v).frontier_image (ConnectedComponent (away L) p) ⟨0,0⟩).mpr f
  rw [translate_component_image,eq] at T
  have E := origin_face_eq H
  change onFrontier (ConnectedComponent (away (translateList v L)) q) ((⟨0,0⟩ : Point R).add v) at T
  rw [E] at T
  have cl := (origin_closure _ _ (P.adjacent_params hmp).1 _).mp T.1
  have x := (originClosed_x _ _ (P.adjacent_params hmp).1 _ cl).1
  have c := P.cosAt_strict (i:=2) (j:=2*(m:Int)) (by omega) (by omega) (by omega)
  rw [P.cosAt_quarter hmp] at c
  change 0≤(0:R)+(-P.adjacentTip) at x
  change 0<(P.z 4).x at c
  unfold OrderedPhase.adjacentTip at x
  grind

theorem OrderedPhase.two_orbits_m_gt_one {m : Nat} (P : OrderedPhase m) (hm : 1<m)
    (F : List PlaneSet) (nd : F.Nodup) (all : ∀ z,z∈F↔P.asPolygon.digonFace z) :
    ∃ k : Nat,2≤k∧F.length=k*(4*m) := by
  obtain ⟨A,ha,ao⟩ := P.has_origin_digon (by omega)
  obtain ⟨B,hb,bo⟩ := P.has_adjacent_digon_not_origin hm
  exact P.asPolygon.at_least_two_orbits_from_origin (by omega) A B ha hb ao bo F nd all

#print axioms OrderedPhase.has_adjacent_digon_not_origin
#print axioms OrderedPhase.two_orbits_m_gt_one
end A359AllOrder
