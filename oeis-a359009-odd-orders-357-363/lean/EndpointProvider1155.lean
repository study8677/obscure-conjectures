import CurveGap1155
import SharedCorner1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

noncomputable def semiY1155 (r t : R) (up : Bool) : R :=
  if up then root (r*r-t*t) else -root (r*r-t*t)

theorem equal_squares_nonneg1155 (x y : R) (x0 : 0≤x) (y0 : 0≤y) (eq : x*x=y*y) : x=y := by
  by_cases z : x+y=0
  · grind only
  · have H : (x+y)*(x-y)=0 := by grind only
    have B := zero_factor_right _ _ z H
    grind only

theorem semicircle_chart_other_mark1155 (P : Polygon 1155) (i j : Fin 1155) (ij : i≠j) :
    let A := P.chord i j ij
    let V := alignCarrier1155 A (P.corner i) (diameterCarrier_at_endpoint _ _ _)
    V.to (P.corner j)=⟨-A.rsq,0⟩ := by
  let A := P.chord i j ij
  let V := alignCarrier1155 A (P.corner i) (diameterCarrier_at_endpoint _ _ _)
  let p := P.corner i
  let q := P.corner j
  let b := p.sub A.center
  have neg : q.sub A.center=⟨-b.x,-b.y⟩ := by
    apply point_ext_rc <;> simp only [p,q,b,A,Polygon.corner,Polygon.chord,diameterCarrier,scale,Point.add,Point.sub] <;> grind only
  have pA : A.has p := diameterCarrier_at_endpoint _ _ _
  change b.normSq-A.rsq=0 at pA
  change alignCircle b (q.sub A.center)=_
  rw [neg]
  apply point_ext_rc <;> simp only [alignCircle,Point.dot,Point.cross,Point.normSq] at pA ⊢ <;> grind only

theorem has_regular_edge_ends1155 (P : Polygon 1155) : EndpointProvider1155 P := by
  classical
  intro A p am pr pa
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff A).mp am
  let A := P.chord i j ij
  let r := A.rsq
  let k := P.corner i
  let l := P.corner j
  have ka : A.has k := diameterCarrier_at_endpoint _ _ _
  let V := alignCarrier1155 A k ka
  have ik : V.to k=⟨r,0⟩ := alignCarrier_at1155 A k ka
  have il : V.to l=⟨-r,0⟩ := semicircle_chart_other_mark1155 P i j ij
  have km : k∈P.marks := List.mem_ofFn.mpr ⟨i,rfl⟩
  have lm : l∈P.marks := List.mem_ofFn.mpr ⟨j,rfl⟩
  have la : A.has l := by
    have h := alignCarrier_power1155 A k ka l
    change (V.to l).normSq-r*r=r*A.power l at h
    rw [il] at h
    simp only [Point.normSq] at h
    change A.power l=0
    exact zero_factor_right r (A.power l) (by have := A.positive;change 0<r at this;grind only) (by grind only)
  let q := V.to p
  have pq : q.normSq=r*r := by
    have H := alignCarrier_power1155 A k ka p
    change q.normSq-r*r=r*A.power p at H
    change A.power p=0 at pa
    rw [pa] at H
    grind only
  have nz : q.y≠0 := by
    intro eq
    have rr : q.x*q.x=r*r := by simp only [Point.normSq] at pq;grind only
    have h : (q.x-r)*(q.x+r)=0 := by grind only
    by_cases plus : q.x=r
    · have H : V.to p=V.to k := by rw [ik];exact point_ext_rc _ _ plus eq
      have I := congrArg V.inv H
      rw [V.it,V.it] at I
      exact pr.1 (I.symm ▸ km)
    · have g := zero_factor_right _ _ (show q.x-r≠0 by grind only) h
      have minus : q.x= -r := by grind only
      have H : V.to p=V.to l := by rw [il];exact point_ext_rc _ _ minus eq
      have I := congrArg V.inv H
      rw [V.it,V.it] at I
      exact pr.1 (I.symm ▸ lm)
  have ysq : 0<q.y*q.y := by
    by_cases p0 : 0<q.y
    · exact mul_pos p0 p0
    · have H := mul_pos (show 0< -q.y by grind only) (show 0< -q.y by grind only)
      grind only
  have qbounds : -r<q.x ∧ q.x<r := by
    have ar := A.positive
    simp only [Point.normSq] at pq
    constructor
    · by_cases t : -r<q.x
      · exact t
      · have H := mul_nonneg (show 0≤ -r-q.x by grind only) (show 0≤r-q.x by grind only)
        grind only
    · by_cases t : q.x<r
      · exact t
      · have H := mul_nonneg (show 0≤q.x-r by grind only) (show 0≤q.x+r by grind only)
        grind only
  let up : Bool := decide (0<q.y)
  let f := fun t : R=>V.inv ⟨t,semiY1155 r t up⟩
  have known (t : R) (tl : -r≤t) (th : t≤r) :
      let X := V.to (f t)
      X.x=t ∧ A.has (f t) := by
    have H : V.to (f t)=⟨t,semiY1155 r t up⟩ := V.ti _
    have ok : 0≤r*r-t*t := by
      have m := mul_nonneg (show 0≤r+t by grind only) (show 0≤r-t by grind only)
      grind only
    have hrt := (root_spec ok).2
    have C := alignCarrier_power1155 A k ka (f t)
    change (V.to (f t)).normSq-r*r=r*A.power (f t) at C
    rw [H] at C
    refine ⟨congrArg Point.x H,?_⟩
    apply zero_factor_right r _ (by have := A.positive;grind only)
    rw [←C]
    simp only [Point.normSq,semiY1155]
    split <;> grind only
  have uniq (z : Point R) (za : A.has z)
      (zn : if up then 0≤(V.to z).y else (V.to z).y≤0) :
      f (V.to z).x=z := by
    let w := V.to z
    have H := alignCarrier_power1155 A k ka z
    change w.normSq-r*r=r*A.power z at H
    change A.power z=0 at za
    rw [za] at H
    have sq : w.y*w.y=r*r-w.x*w.x := by simp only [Point.normSq] at H;grind only
    have r0 : 0≤r*r-w.x*w.x := by rw [←sq];exact zsq_nonneg _
    have m := root_spec r0
    have ey : semiY1155 r w.x up=w.y := by
      change (if up then 0≤w.y else w.y≤0) at zn
      unfold semiY1155
      cases k0 : up <;> simp only [k0,Bool.false_eq_true,ite_false,ite_true] at zn ⊢
      · have n := equal_squares_nonneg1155 _ (-w.y) m.1 (by grind only) (by grind only)
        grind only
      · exact equal_squares_nonneg1155 _ _ m.1 zn (by grind only)
    change V.inv ⟨w.x,semiY1155 r w.x up⟩=z
    rw [ey]
    exact V.it z
  have FC : SegmentContinuous f := by
    have h (s : R) : SeqContinuous (fun t=>semiY1155 s t up) := by
      unfold semiY1155
      split
      · exact cont_root (cont_sub (cont_const _) (cont_mul cont_id cont_id))
      · intro a t av
        exact limit_neg _ _ ((cont_root (cont_sub (cont_const _) (cont_mul cont_id cont_id))) _ _ av)
    exact ⟨fun x t c=>(V.ci _ _ ⟨c,h r _ _ c⟩).1,fun x t c=>(V.ci _ _ ⟨c,h r _ _ c⟩).2⟩
  let keep : Point R→Bool := fun z=>decide (A.has z ∧ ¬regular P.carriers P.marks z ∧
    if up then 0≤(V.to z).y else (V.to z).y≤0)
  let E := (exceptional P.carriers P.marks).filter keep
  let T := E.map (fun z=>(V.to z).x)
  have push (z : Point R) (on : A.has z) (bad : ¬regular P.carriers P.marks z)
      (sign : if up then 0≤(V.to z).y else (V.to z).y≤0) : (V.to z).x∈T := by
    have zm : z∈exceptional P.carriers P.marks :=
      Classical.byContradiction (fun ne=>bad (regular_if_not_exceptional _ _ z ⟨A,am,on⟩ ne))
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨zm,decide_eq_true ⟨on,bad,sign⟩⟩,rfl⟩
  have pull (t : R) (tm : t∈T) : ¬regular P.carriers P.marks (f t) := by
    obtain ⟨z,zh,hz⟩ := List.mem_map.mp tm
    have Z : A.has z ∧ ¬regular P.carriers P.marks z ∧
        (if up then 0≤(V.to z).y else (V.to z).y≤0) :=
      _root_.of_decide_eq_true (List.mem_filter.mp zh).2
    rw [←hz,uniq z Z.1 Z.2.2]
    exact Z.2.1
  have left : -r∈T := by
    have h := push l la (fun z=>z.1 lm) (by rw [il];cases up <;> simp)
    rwa [il] at h
  have right : r∈T := by
    have h := push k ka (fun z=>z.1 km) (by rw [ik];cases up <;> simp)
    rwa [ik] at h
  have qsign : if up then 0≤(V.to p).y else (V.to p).y≤0 := by
    dsimp [up,q]
    split <;> grind only
  have qeq : f q.x=p := uniq p pa qsign
  have qnot : q.x∉T := by intro h;have J := pull q.x h;rw [qeq] at J;exact J pr
  obtain ⟨d,e,dm,em,dl,dx,xe,er,no⟩ := Recovery1155.finite_gap1155 T (-r) q.x r left right qbounds.1 qbounds.2 qnot
  have dr : d≤r := by have := qbounds.2;grind only
  have el : -r≤e := by have := qbounds.1;grind only
  have inside (z : R) (a : d<z) (b : z<e) : regular P.carriers P.marks (f z) := by
    apply Classical.byContradiction
    intro n
    have m := known z (by grind only) (by grind only)
    have H : if up then 0≤(V.to (f z)).y else (V.to (f z)).y≤0 := by
      have J : V.to (f z)=⟨z,semiY1155 r z up⟩ := V.ti _
      rw [J]
      have s := mul_nonneg (show 0≤r+z by grind only) (show 0≤r-z by grind only)
      have rootn := root_nonneg (show 0≤r*r-z*z by grind only)
      cases up <;> simp only [semiY1155,Bool.false_eq_true,ite_false,ite_true] <;> grind only
    exact no z a b (m.1 ▸ push (f z) m.2 n H)
  have cl := Recovery1155.curve_gap_ends1155 f FC (regular P.carriers P.marks) p d q.x e dx xe qeq inside
  have D := known d dl dr
  have E₁ := known e el er
  have dn : f d≠f e := by
    intro h
    have E := congrArg (fun z=>(V.to z).x) h
    rw [D.1,E₁.1] at E
    grind only
  exact ⟨f d,f e,dn,D.2,E₁.2,pull d dm,pull e em,cl.1,cl.2⟩

#print axioms has_regular_edge_ends1155
end A359AllOrder
