import CapRegularPolygonCore
import CircularArcConnected

namespace A359009.CapFiniteNeighbors
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapSingularFinite CapRegularPolygonCore CapArrangement CapPhaseIso CircularStereographic CircularArcConnected ChordSeparation

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem nearest_left (L : List F) (x : F) :
    (∃ a ∈ L,a<x ∧ ∀ y∈L,y<x→y≤a) ∨ (∀ y∈L,x≤y) := by
  induction L with
  | nil => exact Or.inr (by simp)
  | cons z L IH =>
    by_cases Z : z<x
    · left
      rcases IH with ⟨a,A,AX,Max⟩|No
      · by_cases E : a≤z
        · refine ⟨z,List.mem_cons_self,Z,?_⟩
          intro y Y Yx
          rcases List.mem_cons.mp Y with rfl|Y
          · exact Std.le_refl _
          · exact Std.le_trans (Max y Y Yx) E
        · refine ⟨a,List.mem_cons_of_mem _ A,AX,?_⟩
          intro y Y Yx
          rcases List.mem_cons.mp Y with rfl|Y
          · grind
          · exact Max y Y Yx
      · refine ⟨z,List.mem_cons_self,Z,?_⟩
        intro y Y Yx
        rcases List.mem_cons.mp Y with rfl|Y
        · exact Std.le_refl _
        · have := No y Y
          grind
    · have Z' : x≤z := by grind
      rcases IH with ⟨a,A,AX,Max⟩|No
      · left
        refine ⟨a,List.mem_cons_of_mem _ A,AX,?_⟩
        intro y Y Yx
        rcases List.mem_cons.mp Y with rfl|Y
        · grind
        · exact Max y Y Yx
      · right
        intro y Y
        rcases List.mem_cons.mp Y with rfl|Y
        · exact Z'
        · exact No y Y

theorem nearest_right (L : List F) (x : F) :
    (∃ a ∈ L,x<a ∧ ∀ y∈L,x<y→a≤y) ∨ (∀ y∈L,y≤x) := by
  rcases nearest_left (L.map (fun a=> -a)) (-x) with Left|None
  · obtain ⟨a,A,B,C⟩ := Left
    obtain ⟨u,U,F⟩ := List.mem_map.mp A
    rw [←F] at B C
    refine Or.inl ⟨u,U,by grind,?_⟩
    intro y Y Yx
    have D := C (-y) (List.mem_map.mpr ⟨y,Y,rfl⟩) (by grind)
    grind
  · right
    intro y Y
    have D := None (-y) (List.mem_map.mpr ⟨y,Y,rfl⟩)
    grind

theorem param_injective (c u : Pt) (N : 0<norm u) (s t : F) (E : point c u s=point c u t) :
    s=t := by
  by_cases H : s<t
  · have Q := (side_parameter_iff c u s t N).2.mpr H
    rw [←E] at Q
    unfold side SupportGeometry.det at Q
    simp only [re_sub,im_sub] at Q
    grind
  · by_cases J : t<s
    · have Q := (side_parameter_iff c u s t N).1.mpr J
      rw [←E] at Q
      unfold side SupportGeometry.det at Q
      simp only [re_sub,im_sub] at Q
      grind
    · grind

theorem finite_param_preimage (c u : Pt) (N : 0<norm u) (S : List Pt) :
    ∃ T : List F,∀ t,t∈T↔point c u t∈S := by
  classical
  induction S with
  | nil => exact ⟨[],by simp⟩
  | cons p S IH =>
    obtain ⟨T,Q⟩ := IH
    by_cases H : ∃ a,point c u a=p
    · obtain ⟨a,A⟩ := H
      refine ⟨a::T,?_⟩
      intro t
      simp only [List.mem_cons,Q]
      rw [←A]
      exact or_congr ⟨fun E=>congrArg (point c u) E,fun E=>param_injective c u N _ _ E⟩ Iff.rfl
    · refine ⟨T,?_⟩
      intro t
      rw [List.mem_cons,Q]
      exact ⟨Or.inr,fun E=>E.elim (fun F=>False.elim (H ⟨t,F⟩)) id⟩

theorem finite_singular_parameters (P : Nat→Pt) (A : CenterDistinct P)
    (c u : Pt) (N : 0<norm u) :
    ∃ T : List F,∀ t,t∈T↔SingularAt P (point c u t) := by
  obtain ⟨S,H⟩ := finite_singular P A
  obtain ⟨T,Q⟩ := finite_param_preimage c u N S
  exact ⟨T,fun t=>(Q t).trans (H _)⟩

end A359009.CapFiniteNeighbors
