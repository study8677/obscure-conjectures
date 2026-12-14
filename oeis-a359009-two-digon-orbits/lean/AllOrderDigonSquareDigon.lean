import AllOrderDigonSquareArrangement
import AllOrderDigonAdjacentModel

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem square_arc_non_tips (side : Bool) (p : Point R) (h : squareArc side p) :
    p≠⟨2,0⟩ ∧ p≠⟨0,2⟩ := by
  constructor <;> intro e <;> subst p <;>
    have a := h.1 <;> unfold squareDiff at a <;> dsimp at a <;> grind

theorem OrderedPhase.square_arc_regular (P : OrderedPhase 1)
    (side : Bool) (p : Point R) (h : squareArc side p) :
    regularBoundary P.asPolygon.carriers P.asPolygon.marks squareAnchor p := by
  have nm : squareNE∈P.asPolygon.carriers := (P.square_carriers _).mpr (Or.inl rfl)
  have om : squareOuter∈P.asPolygon.carriers := (P.square_carriers _).mpr (Or.inr (Or.inl rfl))
  obtain ⟨nt₁,nt₂⟩ := square_arc_non_tips side p h
  have finish (C : Carrier) (cm : C∈P.asPolygon.carriers) (cp : C.has p)
      (cl : squareClosed p) (ni : ¬squareInside p)
      (uniq : ∀ d,d=squareNE∨d=squareOuter→d.has p→d=C) :
      regularBoundary P.asPolygon.carriers P.asPolygon.marks squareAnchor p := by
    obtain ⟨u,v,w⟩ := square_closed_foreign_clear p cl nt₁ nt₂
    refine ⟨⟨P.square_no_marks p cl nt₁ nt₂,C,cm,cp,?_⟩,?_⟩
    · intro d dm dp
      rcases (P.square_carriers d).mp dm with e|e|e|e|e
      · exact uniq d (Or.inl e) dp
      · exact uniq d (Or.inr e) dp
      · subst d; unfold Carrier.has at dp;grind
      · subst d; unfold Carrier.has at dp;grind
      · subst d; unfold Carrier.has at dp;grind
    · unfold onFrontier
      rw [P.square_face_eq]
      exact ⟨(square_closure p).mpr cl,ni⟩
  cases side with
  | true =>
    obtain ⟨o,q⟩ := square_arc_NE_power p h
    have e : squareNE.power p=0 := o
    have cl : squareClosed p := by
      rw [square_ne_power] at e
      rw [square_outer_power] at q
      exact ⟨by grind,by grind⟩
    refine finish squareNE nm o cl (fun z=>by have f := ((square_inside_iff_powers p).mp z).1;grind) ?_
    intro d dcase dp
    rcases dcase with z|z
    · exact z
    · subst d;unfold Carrier.has at dp;grind
  | false =>
    obtain ⟨o,q⟩ := square_arc_outer_power p h
    have e : squareOuter.power p=0 := o
    have cl : squareClosed p := by
      rw [square_outer_power] at e
      rw [square_ne_power] at q
      exact ⟨by grind,by grind⟩
    refine finish squareOuter om o cl (fun z=>by have f := ((square_inside_iff_powers p).mp z).2;grind) ?_
    intro d dcase dp
    rcases dcase with z|z
    · subst d;unfold Carrier.has at dp;grind
    · exact z

theorem OrderedPhase.square_regular_iff (P : OrderedPhase 1) (p : Point R) :
    regularBoundary P.asPolygon.carriers P.asPolygon.marks squareAnchor p ↔
    squareArc true p ∨ squareArc false p := by
  constructor
  · rintro ⟨rg,fr⟩
    unfold onFrontier at fr
    rw [P.square_face_eq] at fr
    have cl := (square_closure p).mp fr.1
    have bad (h : p=⟨2,0⟩ ∨ p=⟨0,2⟩) : False := by
      have nm : squareNE∈P.asPolygon.carriers := (P.square_carriers _).mpr (Or.inl rfl)
      have om : squareOuter∈P.asPolygon.carriers := (P.square_carriers _).mpr (Or.inr (Or.inl rfl))
      obtain ⟨a,b⟩ := square_tip_powers p h
      exact square_defining_distinct (regular_unique rg nm om a b)
    rcases square_frontier_cases p cl fr.2 with a|b|c
    · exact False.elim (bad (Or.inl a))
    · exact False.elim (bad (Or.inr b))
    · exact c
  · rintro (a|b)
    · exact P.square_arc_regular true p a
    · exact P.square_arc_regular false p b

theorem OrderedPhase.square_edge_component (P : OrderedPhase 1)
    (side : Bool) (p q : Point R) (hp : squareArc side p) :
    ConnectedComponent (regularBoundary P.asPolygon.carriers P.asPolygon.marks squareAnchor) p q
      ↔ squareArc side q := by
  let L := P.asPolygon.carriers
  let M := P.asPolygon.marks
  let B := regularBoundary L M squareAnchor
  constructor
  · intro con
    obtain ⟨K,kc,ki,kp,kq⟩ := con
    have reg := (P.square_regular_iff q).mp (ki q kq)
    have hold (C : Carrier) (cm : C∈L) (cp : C.has p) : C.has q :=
      carrier_constant_on_regular_component L M B (fun _ a=>a.1) C cm p q ⟨K,kc,ki,kp,kq⟩ cp
    cases side with
    | true =>
      rcases reg with e|e
      · exact e
      · have cm : squareNE∈L := (P.square_carriers _).mpr (Or.inl rfl)
        have z := hold squareNE cm (square_arc_NE_power p hp).1
        have w := (square_arc_outer_power q e).2
        unfold Carrier.has at z
        grind
    | false =>
      rcases reg with e|e
      · have cm : squareOuter∈L := (P.square_carriers _).mpr (Or.inr (Or.inl rfl))
        have z := hold squareOuter cm (square_arc_outer_power p hp).1
        have w := (square_arc_NE_power q e).2
        unfold Carrier.has at z
        grind
      · exact e
  · intro hq
    exact ⟨squareArc side,squareArc_connected side,P.square_arc_regular side,hp,hq⟩

theorem square_arc_has_point (side : Bool) : ∃ p,squareArc side p := by
  refine ⟨squarePoint (squareArcX side 0) 0,?_⟩
  unfold squareArc
  rw [square_sum_inverse,square_diff_inverse]
  exact ⟨by grind,rfl⟩

theorem OrderedPhase.square_has_two_edges (P : OrderedPhase 1) :
    twoBoundaryEdges (regularBoundary P.asPolygon.carriers P.asPolygon.marks squareAnchor) := by
  obtain ⟨a,ha⟩ := square_arc_has_point true
  obtain ⟨b,hb⟩ := square_arc_has_point false
  have nd : squareArc true≠squareArc false := by
    intro e
    have z := (square_arc_NE_power a ha).1
    have w := (square_arc_outer_power a (e ▸ ha)).2
    unfold Carrier.has at z
    grind
  refine ⟨squareArc true,squareArc false,nd,
    ⟨a,P.square_arc_regular _ _ ha,fun q=>(P.square_edge_component _ _ q ha).symm⟩,
    ⟨b,P.square_arc_regular _ _ hb,fun q=>(P.square_edge_component _ _ q hb).symm⟩,?_⟩
  rintro E ⟨p,rg,ep⟩
  rcases (P.square_regular_iff p).mp rg with a|a
  · left;funext q;exact propext ((ep q).trans (P.square_edge_component _ _ q a))
  · right;funext q;exact propext ((ep q).trans (P.square_edge_component _ _ q a))

theorem OrderedPhase.has_square_digon_not_origin (P : OrderedPhase 1) :
    ∃ A,P.asPolygon.digonFace A∧¬onFrontier A ⟨0,0⟩ := by
  refine ⟨ConnectedComponent (away P.asPolygon.carriers) squareAnchor,
    ⟨squareAnchor,P.square_inside_away _ square_anchor_inside,rfl,P.square_has_two_edges⟩,?_⟩
  rw [P.square_face_eq]
  intro h
  have z := ((square_closure _).mp h.1).2
  dsimp [Point.normSq] at z
  grind

theorem OrderedPhase.two_orbits_all {m : Nat} (P : OrderedPhase m) (hm : 0<m)
    (F : List PlaneSet) (nd : F.Nodup) (all : ∀ z,z∈F↔P.asPolygon.digonFace z) :
    ∃ k : Nat,2≤k∧F.length=k*(4*m) := by
  by_cases e : m=1
  · subst m
    obtain ⟨A,ha,ao⟩ := P.has_origin_digon (by decide)
    obtain ⟨B,hb,bo⟩ := P.has_square_digon_not_origin
    exact P.asPolygon.at_least_two_orbits_from_origin (by decide) A B ha hb ao bo F nd all
  · exact P.two_orbits_m_gt_one (by omega) F nd all

#print axioms OrderedPhase.has_square_digon_not_origin
#print axioms OrderedPhase.two_orbits_all
end A359AllOrder
