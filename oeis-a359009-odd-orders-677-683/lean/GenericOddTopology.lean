import NoUnbounded1155
import EndpointProvider1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

theorem frontier_on_distinct_two_supports_generic {n : Nat} (nh : 3≤n) (P : Polygon n) (w : Point R)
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
    have C := polygon_crosses_each_carrier nh P A aM
    exact single_carrier_impossible L w wa A aM C.1 C.2
      (fun z hz=>(front z hz).elim id (fun s=>eq.symm ▸ s))
  exact ⟨A,B,E,F,aM,bM,distinct,EE,FF,Ea,Fb,front⟩

theorem marks_have_two_supports_generic {n : Nat} (nh : 3≤n) (P : Polygon n) (p : Point R) (pm : p∈P.marks) :
    ∃ A B : Carrier,A∈P.carriers ∧ B∈P.carriers ∧ A≠B ∧ A.has p ∧ B.has p := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp pm
  obtain ⟨j,ij0,_⟩ := polygon_third_index nh i i
  obtain ⟨k,ik0,jk⟩ := polygon_third_index nh i j
  let A := P.chord i j ij0
  let B := P.chord i k ik0
  have am : A∈P.carriers := (P.carriers_iff _).mpr ⟨i,j,ij0,rfl⟩
  have bm : B∈P.carriers := (P.carriers_iff _).mpr ⟨i,k,ik0,rfl⟩
  have ar : A.has (P.corner i) := diameterCarrier_at_endpoint _ _ _
  have br : B.has (P.corner i) := diameterCarrier_at_endpoint _ _ _
  exact ⟨A,B,am,bm,(fun eq=>jk (P.chords_at_same_anchor_inj i j k ij0 ik0 eq)),ar,br⟩

theorem lone_front_regular_generic {n : Nat} (nh : 3≤n) (odd : n%2=1) (P : Polygon n) (w p : Point R) (A B : Carrier)
    (am : A∈P.carriers) (pa : A.has p) (pb : ¬B.has p)
    (hp : onFrontier (ConnectedComponent (away P.carriers) w) p)
    (cover : ∀ z,onFrontier (ConnectedComponent (away P.carriers) w) z→A.has z∨B.has z) :
    regular P.carriers P.marks p := by
  classical
  have one (C : Carrier) (cm : C∈P.carriers) (cp : C.has p) : C=A := by
    by_cases eq : C=A
    · exact eq
    · have H := P.odd_carriers_transverse odd A C am cm (Ne.symm eq) p pa cp
      have e : (C.center.sub A.center).dot (perp (p.sub C.center))=
          -tangencyDet (p.sub A.center) (p.sub C.center) := by
        unfold tangencyDet
        simp only [perp,Point.dot,Point.sub]
        grind only
      have K : (C.center.sub A.center).dot (perp (p.sub C.center))≠0 := by
        rw [e]
        grind only
      exact False.elim (no_transverse_third_on_lone_front1155 _ _ _ A B C am cm pa pb cp K hp cover)
  refine ⟨?_,A,am,pa,one⟩
  intro pm
  obtain ⟨C,D,cm,dm,cd,cp,dp⟩ := marks_have_two_supports_generic nh P p pm
  exact cd ((one C cm cp).trans (one D dm dp).symm)

def EndpointProviderGeneric {n : Nat} (P : Polygon n) : Prop :=
  ∀ (A : Carrier) (p : Point R), A∈P.carriers→regular P.carriers P.marks p→A.has p→
    let E := ConnectedComponent (regular P.carriers P.marks) p
    ∃ x y,x≠y ∧ A.has x ∧ A.has y ∧
      ¬regular P.carriers P.marks x ∧ ¬regular P.carriers P.marks y ∧ BoxClosure E x ∧ BoxClosure E y

theorem semicircle_chart_other_mark_generic {n : Nat} (P : Polygon n) (i j : Fin n) (ij : i≠j) :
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

theorem has_regular_edge_ends_generic {n : Nat} (P : Polygon n) : EndpointProviderGeneric P := by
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
  have il : V.to l=⟨-r,0⟩ := semicircle_chart_other_mark_generic P i j ij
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

theorem any_odd_digon_has_two_shared_corners {n : Nat} (nh : 3≤n) (odd : n%2=1)
    (P : Polygon n)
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
  obtain ⟨A,B,E,G,am,bm,ab,Ec,Gc,EA,GB,F⟩ := frontier_on_distinct_two_supports_generic nh P w wa two
  obtain ⟨p,pB,pEq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ E Ec
  obtain ⟨q,qB,qEq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ G Gc
  have pa : A.has p := EA p (pEq.symm ▸ component_own_point _ _ pB.1)
  have qb : B.has q := GB q (qEq.symm ▸ component_own_point _ _ qB.1)
  obtain ⟨x,y,xy,xa,ya,xs,ys,xe,ye⟩ := has_regular_edge_ends_generic P A p am pB.1 pa
  obtain ⟨u,v,uv,ub,vb,us,vs,ug,vg⟩ := has_regular_edge_ends_generic P B q bm qB.1 qb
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
    exact xs (lone_front_regular_generic nh odd P w x A B am xa Bx f F)
  have getA (x : Point R) (xb : B.has x) (xs : ¬regular P.carriers P.marks x)
      (xg : BoxClosure (ConnectedComponent (regular P.carriers P.marks) q) x) : A.has x := by
    apply Classical.byContradiction
    intro Ax
    have f := closure_of_regular_edge_on_face_front1155 _ _ _ w B bm rfl fG x xb xg
    exact xs (lone_front_regular_generic nh odd P w x B A bm xb Ax f (fun z hz=>(F z hz).symm))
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


#print axioms any_odd_digon_has_two_shared_corners
end A359AllOrder
