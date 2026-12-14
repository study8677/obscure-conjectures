import AllOrderDigonChord

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem distinct_unit_vertices_noncollinear (a b c : Point R)
    (ha : a.normSq=1) (hb : b.normSq=1) (hc : c.normSq=1)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (b.sub a).cross (c.sub a)≠0 := by
  intro col
  let d := b.sub a
  let n := perp d
  have d0 := point_sub_ne_coord b a (fun h=>ab h.symm)
  have nz : n.x≠0∨n.y≠0 := by
    rcases d0 with x|y
    · exact Or.inr x
    · exact Or.inl (by change -d.y≠0;grind)
  have orth : n.dot (c.sub a)=0 := by
    have e : n.dot (c.sub a)=(b.sub a).cross (c.sub a) := by grind [Point.dot,perp,Point.cross,Point.sub]
    rwa [e]
  obtain ⟨t,H⟩ := perpendicular_spans n (c.sub a) nz orth
  let s := -t
  have ce : c=a.add (scale s d) := by
    have x := congrArg Point.x H
    have y := congrArg Point.y H
    apply point_ext_rc <;> grind [scale,perp,Point.add,Point.sub]
  have base : 2*a.dot d= -d.normSq := by grind [Point.dot,Point.sub,Point.normSq]
  have E : c.normSq=a.normSq+2*s*(a.dot d)+(s*s)*d.normSq := by
    rw [ce]
    grind [Point.normSq,Point.add,Point.dot,scale]
  have E' : c.normSq=a.normSq+s*(2*a.dot d)+(s*s)*d.normSq := by grind
  have F : s*((s-1)*d.normSq)=0 := by rw [hc,ha,base] at E';grind
  by_cases s0 : s=0
  · apply ac
    rw [ce,s0]
    apply point_ext_rc <;> grind [Point.add,scale]
  · have R := zero_factor_right _ _ s0 F
    have Z : d.normSq*(s-1)=0 := by grind
    have O := zero_factor_right _ _ (show d.normSq≠0 from by
      have q := norm_positive_of_nonzero_coord d d0;grind) Z
    have one : s=1 := by grind
    apply bc
    rw [ce,one]
    apply point_ext_rc <;> grind [Point.add,Point.sub,scale]

#print axioms distinct_unit_vertices_noncollinear
end A359AllOrder
