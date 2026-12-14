import SeedLeftArc1155
import ChartDigon1155
import N1155Count2310

namespace N1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 500000

theorem seedMark_not_regular1155 (a : Point R) (n : (frame a).normSq≠0) (j : Nat) (h : j<1155) :
    ¬GraphRegular a (seedBoundaryMark1155 a j) := by
  intro r
  apply r.1
  exact ⟨j,h,back_chart a ((a.cpow j).scalePow 2) n⟩

theorem seedMarks_antipodal1155 (a : Point R) (flag : Bool) :
    markAntipode1155 (if flag then (data a).d else 0) (seedBoundaryMark1155 a (if flag then 1153 else 0)) =
      seedBoundaryMark1155 a (if flag then 214 else 22) := by
  have sum_chart (x y : Point R) :
      (chart a (x.scalePow 2)).add (chart a (y.scalePow 2))=(chart a (x.add y)).scalePow 2 := by
    apply point_ext_rc <;> simp only [chart,orient,Point.dot,Point.cross,Point.add,Point.sub,Point.scalePow] <;> grind only
  have zero : chart a (centerA a)=(⟨0,0⟩ : Point R) := by
    apply point_ext_rc <;> simp only [chart,orient,Point.dot,Point.cross,Point.sub] <;> grind only
  have big : chart a (centerB a)=(⟨(data a).d,0⟩ : Point R) := by
    change orient (frame a) (frame a)=_
    apply point_ext_rc <;> simp only [orient,Point.dot,Point.cross,data,Point.normSq] <;> grind only
  have L := sum_chart (a.cpow 0) (a.cpow 22)
  have K := sum_chart (a.cpow 1153) (a.cpow 214)
  have eq : (a.cpow 1153).add (a.cpow 214)=centerB a := by
    change (a.cpow 1153).add (a.cpow 214)=(a.cpow 214).add (a.cpow 1153)
    apply point_ext_rc <;> simp only [Point.add] <;> grind only
  change (seedBoundaryMark1155 a 0).add (seedBoundaryMark1155 a 22)=(chart a (centerA a)).scalePow 2 at L
  change (seedBoundaryMark1155 a 1153).add (seedBoundaryMark1155 a 214)=_ at K
  rw [eq,big] at K
  rw [zero] at L
  have a0 := congrArg Point.x L
  have a1 := congrArg Point.y L
  have b0 := congrArg Point.x K
  have b1 := congrArg Point.y K
  simp only [Point.add,Point.scalePow] at a0 a1 b0 b1
  cases flag
  · apply point_ext_rc
    · change 2*0-(seedBoundaryMark1155 a 0).x=(seedBoundaryMark1155 a 22).x
      grind only
    · change -(seedBoundaryMark1155 a 0).y=(seedBoundaryMark1155 a 22).y
      grind only
  · apply point_ext_rc
    · change 2*(data a).d-(seedBoundaryMark1155 a 1153).x=(seedBoundaryMark1155 a 214).x
      grind only
    · change -(seedBoundaryMark1155 a 1153).y=(seedBoundaryMark1155 a 214).y
      grind only

theorem seed_mark_on_short1155 (a : Point R) (hc : Admissible (data a)) :
    (data a).powerSmall (seedBoundaryMark1155 a 0)=0 := by
  apply (chart_zero_iff a _ hc.dpos).1.mp
  unfold chartPower seedBoundaryMark1155
  rw [back_chart a _ (frame_ne_zero a hc)]
  simp only [chordPower,Point.normSq,Point.sub,Point.add,Point.scalePow]
  grind only

theorem seed_mark_on_long1155 (a : Point R) (hc : Admissible (data a)) :
    (data a).powerLarge (seedBoundaryMark1155 a 1153)=0 := by
  apply (chart_zero_iff a _ hc.dpos).2.mp
  unfold chartPower seedBoundaryMark1155
  rw [back_chart a _ (frame_ne_zero a hc)]
  simp only [chordPower,Point.normSq,Point.sub,Point.add,Point.scalePow]
  grind only

theorem seed_both_zero_corners1155 (c : CapData) (hc : Admissible c) (x : Point R)
    (a : c.powerSmall x=0) (b : c.powerLarge x=0) : c.corners x := by
  have E := cut_power_difference c x.x x.y
  change c.powerLarge x-c.powerSmall x=2*c.d*(c.u-x.x) at E
  rw [a,b] at E
  have X := zero_factor_right (2*c.d) (c.u-x.x) (by have := hc.dpos;grind only) (by grind only)
  have q : x.x=c.u := by grind only
  refine ⟨?_,q⟩
  unfold CapData.powerSmall at a
  rw [q] at a
  unfold CapData.h2
  grind only

theorem seed_two_corners_signs1155 (c : CapData) (hc : Admissible c) (p q : Point R)
    (a : c.corners p) (b : c.corners q) (ne : p≠q) :
    (p.y<0∧0<q.y)∨(q.y<0∧0<p.y) := by
  have X : p.x=q.x := a.2.trans b.2.symm
  have Y : p.y≠q.y := fun e=>ne (point_ext_rc _ _ X e)
  have H := a.1
  have K := b.1
  have opp := zero_factor_right (p.y-q.y) (p.y+q.y) (by grind only) (by grind only)
  have pos := hc.hpos
  grind only

theorem midpoint_on_seed_arc1155 (c : CapData) (hc : Admissible c) (large : Bool)
    (z : Point R) (zy : z.y=0)
    (left : z.x<(if large then c.d else 0))
    (on : (if large then c.powerLarge z else c.powerSmall z)=0) :
    if large then c.largeArc z else c.smallArc z := by
  have a := slice_data c hc 0 (by have := hc.hpos;grind only)
  cases large
  · change z.x<0 at left
    change c.powerSmall z=0 at on
    change c.smallArc z
    refine ⟨by rw [zy];have := hc.hpos;grind only,?_⟩
    rw [zy]
    have eq : (-z.x)*(-z.x)=c.small-0*0 := by unfold CapData.powerSmall at on;rw [zy] at on;grind only
    have r := root_spec a.1
    have E := A359AllOrder.equal_squares_nonneg1155 (-z.x) (root (c.small-0*0))
      (by grind only) r.1 (by rw [eq,r.2])
    unfold CapData.left
    grind only
  · change z.x<c.d at left
    change c.powerLarge z=0 at on
    change c.largeArc z
    refine ⟨by rw [zy];have := hc.hpos;grind only,?_⟩
    rw [zy]
    have eq : (c.d-z.x)*(c.d-z.x)=c.big-0*0 := by unfold CapData.powerLarge at on;rw [zy] at on;grind only
    have r := root_spec a.2.1
    have E := A359AllOrder.equal_squares_nonneg1155 (c.d-z.x) (root (c.big-0*0))
      (by grind only) r.1 (by rw [eq,r.2])
    unfold CapData.right
    grind only

theorem seed_face_from_arc_fronts1155 (a : Point R) (F : PlaneSet) (face : GraphFace a F)
    (hc : Admissible (data a)) (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (p q : Point R) (pa : (data a).smallArc p) (qa : (data a).largeArc q)
    (pF : BoxClosure F p) (qF : BoxClosure F q) :
    F=(data a).inside := by
  obtain ⟨⟨x,ax,X⟩,_⟩ := face
  have conn : Connected F := by
    have EQ : F=ConnectedComponent (GraphAway a) x := funext (fun z=>propext (X z))
    exact EQ ▸ component_connected _ _
  have BR (z : Point R) (f : F z) : GraphAway a z :=
    in_component_in_set ((X z).mp f)
  let f := chartPower a 0 22
  let g := chartPower a 214 1153
  have smallq := (large_boundary_signs (data a) hc q qa).2
  have largep := (small_boundary_signs (data a) hc p pa).2
  have framePos : 0<(frame a).normSq := hc.dpos
  have hq : f q<0 := by
    have e := (chart_powers_scaled a q hc.dpos).1
    change (frame a).normSq*f q=_ at e
    by_cases h : f q<0
    · exact h
    · have good := mul_nonneg (Std.le_of_lt framePos)
        (show 0≤f q by grind only)
      grind only
  have hp : 0<g p := by
    have e := (chart_powers_scaled a p hc.dpos).2
    change (frame a).normSq*g p=_ at e
    exact Recovery1155.scaled_pos_cut1155 _ _ framePos (by rwa [e])
  obtain ⟨v,vF,vneg⟩ := closure_scalar_neg_reached F f (chartPower_scalar a 0 22) q qF hq
  obtain ⟨w,wF,wpos⟩ := closure_scalar_sign_reached F g (chartPower_scalar a 214 1153) p pF hp
  have inner (z : Point R) (zF : F z) : (data a).inside z := by
    have nz : f z<0 := connected_neg_rigid F f conn (chartPower_scalar a 0 22)
      (fun u hu=>BR u hu 0 22 ⟨by decide,by decide⟩) v z vF zF vneg
    have pz : 0<g z := connected_pos_rigid F g conn (chartPower_scalar a 214 1153)
      (fun u hu=>BR u hu 214 1153 ⟨by decide,by decide⟩) w z wF zF wpos
    have h := chart_powers_scaled a z hc.dpos
    have n := mul_neg_of_pos_of_neg framePos nz
    have p := mul_pos framePos pz
    have n' : (data a).powerSmall z<0 := h.1 ▸ n
    have p' : 0<(data a).powerLarge z := h.2 ▸ p
    unfold CapData.inside CapData.powerSmall CapData.powerLarge at *
    exact ⟨by grind only,by grind only⟩
  have xF : F x := (X x).mpr (component_own_point _ _ ax)
  funext z
  exact propext ((X z).trans (graph_component_iff_cap a x z hc clear (inner x xF)))

#print axioms seed_face_from_arc_fronts1155
end N1155
