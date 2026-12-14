import SeedUnique1155

namespace N1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 6500000

theorem seeded_edge_hits_arc1155 (a : Point R) (H : Covers seedBox (a.scalePow (seedScale:R)))
    (hc : Admissible (data a)) (large : Bool) (E : PlaneSet) (conn : Connected E)
    (on : ∀ x,E x→ (if large then (data a).powerLarge x else (data a).powerSmall x)=0)
    (reg : ∀ x,E x→GraphRegular a x) (p q : Point R)
    (pc : (data a).corners p) (cp : BoxClosure E p) (cq : BoxClosure E q)
    (py : p.y<0) (qy : 0<q.y) :
    ∃ z,E z ∧ (if large then (data a).largeArc z else (data a).smallArc z) := by
  let c := data a
  let b := if large then c.d else 0
  let Q := if large then c.big else c.small
  let jm := if large then 1153 else 0
  let jn := if large then 214 else 22
  let m := seedBoundaryMark1155 a jm
  have n : (frame a).normSq≠0 := frame_ne_zero a hc
  have Mk := seed_mark_cuts1155 a H large
  change 0<m.y ∧ 2*(m.x-b)<2*(b-c.u) ∧ -(2*(b-c.u))<2*(m.x-b) at Mk
  have Qp : 0<Q := by
    have S : 0<c.small := by have := hc.hpos;unfold CapData.h2 at this;have T := zsq_nonneg c.u;grind only
    have L := small_lt_big c hc
    dsimp [Q]
    cases large <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind only
  have mo : (m.x-b)*(m.x-b)+m.y*m.y=Q := by
    cases large
    · have e := seed_mark_on_short1155 a hc
      change c.powerSmall m=0 at e
      change m.x*m.x+m.y*m.y-c.small=0 at e
      change (m.x-0)*(m.x-0)+m.y*m.y=c.small
      grind only
    · have e := seed_mark_on_long1155 a hc
      change c.powerLarge m=0 at e
      change (m.x-c.d)*(m.x-c.d)+m.y*m.y-c.big=0 at e
      change (m.x-c.d)*(m.x-c.d)+m.y*m.y=c.big
      grind only
  have po : (p.x-b)*(p.x-b)+p.y*p.y=Q := by
    obtain ⟨x,y⟩ := corner_powers c p pc
    cases large
    · change p.x*p.x+p.y*p.y-c.small=0 at x
      change (p.x-0)*(p.x-0)+p.y*p.y=c.small
      grind only
    · change (p.x-c.d)*(p.x-c.d)+p.y*p.y-c.big=0 at y
      exact by change (p.x-c.d)*(p.x-c.d)+p.y*p.y=c.big;grind only
  have eon (z : Point R) (ze : E z) : (z.x-b)*(z.x-b)+z.y*z.y=Q := by
    have k := on z ze
    cases large
    · change z.x*z.x+z.y*z.y-c.small=0 at k
      change (z.x-0)*(z.x-0)+z.y*z.y=c.small
      grind only
    · change (z.x-c.d)*(z.x-c.d)+z.y*z.y-c.big=0 at k
      exact by change (z.x-c.d)*(z.x-c.d)+z.y*z.y=c.big;grind only
  have jmb : jm<1155 := by dsimp [jm];cases large <;> decide
  have jnb : jn<1155 := by dsimp [jn];cases large <;> decide
  have avoid (z : Point R) (hz : E z) : z≠m ∧ z≠markAntipode1155 b m := by
    constructor
    · intro u
      change z=seedBoundaryMark1155 a jm at u
      exact seedMark_not_regular1155 a n jm jmb (u ▸ reg z hz)
    · intro u
      have e := seedMarks_antipodal1155 a large
      change markAntipode1155 b m=seedBoundaryMark1155 a jn at e
      exact seedMark_not_regular1155 a n jn jnb ((u.trans e) ▸ reg z hz)
  have xu : p.x=c.u := pc.2
  have bp : m.x-b<b-p.x := by rw [xu];have := Mk.2.1;grind only
  have bm : -(b-p.x)<m.x-b := by rw [xu];have := Mk.2.2;grind only
  obtain ⟨z,zE,y0,L⟩ := marked_circle_forces_left1155 b Q Qp m Mk.1 mo E conn eon avoid p q cp cq py qy
    (markLinear_positive_corner1155 b Q Qp m p Mk.1 mo po bp bm)
  exact ⟨z,zE,midpoint_on_seed_arc1155 c hc large z y0 L (on z zE)⟩

theorem seed_pair_unique_face1155 (a : Point R) (H : Covers seedBox (a.scalePow (seedScale:R)))
    (hc : Admissible (data a)) (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (F : PlaneSet) (face : GraphFace a F) (W : ChartPairCorners1155 a F (0,22) (214,1153)) :
    F=(data a).inside := by
  let c := data a
  have pL (z : Point R) (h : chartPower a 0 22 z=0) : c.powerSmall z=0 :=
    (chart_zero_iff a z hc.dpos).1.mp h
  have pR (z : Point R) (h : chartPower a 214 1153 z=0) : c.powerLarge z=0 :=
    (chart_zero_iff a z hc.dpos).2.mp h
  have PC := seed_both_zero_corners1155 c hc W.p (pL _ W.pA) (pR _ W.pB)
  have QC := seed_both_zero_corners1155 c hc W.q (pL _ W.qA) (pR _ W.qB)
  have run (p q : Point R) (cp : c.corners p) (py : p.y<0) (qy : 0<q.y)
      (pl : BoxClosure W.leftEdge p) (ql : BoxClosure W.leftEdge q)
      (pr : BoxClosure W.rightEdge p) (qr : BoxClosure W.rightEdge q) : F=c.inside := by
    obtain ⟨z,zE,small⟩ := seeded_edge_hits_arc1155 a H hc false W.leftEdge W.leftConn
      (fun x hx=>pL x (W.leftOn x hx)) W.leftReg p q cp pl ql py qy
    obtain ⟨w,wE,large⟩ := seeded_edge_hits_arc1155 a H hc true W.rightEdge W.rightConn
      (fun x hx=>pR x (W.rightOn x hx)) W.rightReg p q cp pr qr py qy
    exact seed_face_from_arc_fronts1155 a F face hc clear z w small large
      (W.leftFront z zE).1 (W.rightFront w wE).1
  rcases seed_two_corners_signs1155 c hc W.p W.q PC QC W.pq with J|J
  · exact run W.p W.q PC J.1 J.2 W.pL W.qL W.pR W.qR
  · exact run W.q W.p QC J.1 J.2 W.qL W.pL W.qR W.pR

#print axioms seed_pair_unique_face1155
end N1155
