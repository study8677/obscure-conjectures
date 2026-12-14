import AllOrderDigonOrbit

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem point_sub_ne_coord (a b : Point R) (h : a≠b) :
    (a.sub b).x≠0∨(a.sub b).y≠0 := by
  by_cases e : (a.sub b).x≠0
  · exact Or.inl e
  · by_cases f : (a.sub b).y≠0
    · exact Or.inr f
    · exfalso
      apply h
      apply point_ext_rc <;> grind [Point.sub]

noncomputable def diameterCarrier (a b : Point R) (h : a≠b) : Carrier :=
  ⟨a.add b,(a.sub b).normSq,norm_positive_of_nonzero_coord _ (point_sub_ne_coord _ _ h)⟩

theorem diameterCarrier_symm (a b : Point R) (h : a≠b) :
    diameterCarrier a b h=diameterCarrier b a (fun e=>h e.symm) := by
  apply Carrier.ext_fields
  · apply point_ext_rc <;> grind [diameterCarrier,Point.add]
  · grind [diameterCarrier,Point.sub,Point.normSq]

theorem diameterCarrier_at_endpoint (a b : Point R) (h : a≠b) :
    (diameterCarrier a b h).has (scale 2 a) := by
  unfold Carrier.has Carrier.power circlePower
  grind [diameterCarrier,scale,Point.add,Point.sub,Point.normSq]

theorem diameterCarrier_centered_rsq (a b : Point R) (h : a≠b) (u : a.normSq=1)
    (z : (diameterCarrier a b h).center=⟨0,0⟩) : (diameterCarrier a b h).rsq=4 := by
  have x := congrArg Point.x z
  have y := congrArg Point.y z
  change a.x+b.x=0 at x
  change a.y+b.y=0 at y
  have bx : b.x= -a.x := by grind
  have by' : b.y= -a.y := by grind
  change (a.x-b.x)*(a.x-b.x)+(a.y-b.y)*(a.y-b.y)=4
  rw [bx,by']
  unfold Point.normSq at u
  grind

theorem diameterCarrier_turn (u a b : Point R) (unit : u.normSq=1) (h : a≠b) :
    (diameterCarrier a b h).turn u =
    diameterCarrier (turn u a) (turn u b) (fun e=>h (turn_injective u unit e)) := by
  apply Carrier.ext_fields
  · apply point_ext_rc <;> grind [diameterCarrier,Carrier.turn,turn,Point.cmul,Point.add]
  · have eq : (turn u a).sub (turn u b)=turn u (a.sub b) := by
      apply point_ext_rc <;> grind [turn,Point.cmul,Point.sub]
    change (a.sub b).normSq=((turn u a).sub (turn u b)).normSq
    rw [eq,norm_turn_unit u _ unit]

#print axioms diameterCarrier_centered_rsq
#print axioms diameterCarrier_turn
end A359AllOrder
