import AllOrderDigonStabilizer

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def insideCarrier (a : Carrier) : PlaneSet := fun q=>(q.sub a.center).normSq<a.rsq
def outsideCarrier (a : Carrier) : PlaneSet := fun q=>a.rsq<(q.sub a.center).normSq

theorem insideCarrier_connected (a : Carrier) : Connected (insideCarrier a) := by
  apply connected_if_closed_under_mix
  intro x y hx hy t l u
  change ((mix x y t).sub a.center).normSq<a.rsq
  rw [mix_sub]
  exact mix_norm_lt _ _ _ _ l u hx hy

theorem outsideCarrier_has_unbounded_ray (a : Carrier) (p : Point R) (hp : outsideCarrier a p) :
    ∃ E : PlaneSet,E p ∧ Connected E ∧ (∀ q,E q→outsideCarrier a q) ∧ unbounded E := by
  let w := p.sub a.center
  let v := perp w
  have q : a.rsq<w.normSq := hp
  have wr : 0<w.normSq := by have h := a.positive;grind
  have hv : v.x≠0∨v.y≠0 := by
    by_cases h : v.x≠0
    · exact Or.inl h
    · by_cases z : v.y≠0
      · exact Or.inr z
      · exfalso
        unfold v perp at h z
        change ¬ -w.y≠0 at h
        change ¬w.x≠0 at z
        have wx : w.x=0 := by grind
        have wy : w.y=0 := by grind
        unfold Point.normSq at wr
        rw [wx,wy] at wr
        grind
  have outray : ∀ q,ray p v q→outsideCarrier a q := by
    rintro b ⟨t,ht,rfl⟩
    have eq : ((p.add (scale t v)).sub a.center).normSq=w.normSq+(t*t)*v.normSq := by
      grind [Point.normSq,Point.add,Point.sub,scale,perp]
    have non := mul_nonneg (zsq_nonneg t) (normSq_nonneg v)
    unfold outsideCarrier
    grind
  refine ⟨ray p v,ray_starts p v,ray_connected p v,outray,?_⟩
  rintro ⟨B,H⟩
  rcases hv with x|y
  · exact coord_ray_unbounded p.x v.x x B (fun t ht =>
      let j := H _ ⟨t,ht,rfl⟩
      ⟨j.1,j.2.1⟩)
  · exact coord_ray_unbounded p.y v.y y B (fun t ht =>
      let j := H _ ⟨t,ht,rfl⟩
      ⟨j.2.2.1,j.2.2.2⟩)

theorem bounded_single_carrier_impossible
    (L : List Carrier) (p : Point R) (hpa : away L p)
    (a : Carrier) (am : a∈L)
    (insideDrawn : ∃ b, drawn L b∧insideCarrier a b)
    (hf : ∀ q,onFrontier (ConnectedComponent (away L) p) q→a.has q)
    (hb : ¬ unbounded (ConnectedComponent (away L) p)) : False := by
  classical
  let A := ConnectedComponent (away L) p
  have pa : A p := component_own_point _ p hpa
  have ho := component_set_open (away L) (graph_complement_open L) p
  by_cases h : insideCarrier a p
  · obtain ⟨b,bDraw,bInside⟩ := insideDrawn
    have sep : ∀ q,BoxClosure A q→¬ A q→¬ insideCarrier a q := by
      intro q c qn j
      have z := hf q ⟨c,qn⟩
      change (q.sub a.center).normSq-a.rsq=0 at z
      change (q.sub a.center).normSq<a.rsq at j
      grind
    have bj := contained_component_of_frontier_disjoint A (insideCarrier a) ho sep p b pa
      ⟨_,insideCarrier_connected a,fun _ z=>z,h,bInside⟩
    exact in_component_in_set bj bDraw
  · have hr : outsideCarrier a p := by
      have k : a.power p≠0 := fun z=>hpa ⟨a,am,z⟩
      change (p.sub a.center).normSq-a.rsq≠0 at k
      change ¬ (p.sub a.center).normSq<a.rsq at h
      unfold outsideCarrier
      grind
    have sep : ∀ q,BoxClosure A q→¬ A q→¬ outsideCarrier a q := by
      intro q c qn j
      have z := hf q ⟨c,qn⟩
      change (q.sub a.center).normSq-a.rsq=0 at z
      change a.rsq<(q.sub a.center).normSq at j
      grind
    obtain ⟨E,ep,ec,esp,unb⟩ := outsideCarrier_has_unbounded_ray a p hr
    apply hb
    rintro ⟨B,H⟩
    apply unb
    exact ⟨B,fun q hq=>H q (contained_component_of_frontier_disjoint A _ ho sep p q pa
      ⟨E,ec,esp,ep,hq⟩)⟩

theorem bounded_digon_rotational_stabilizer_trivial_given_arrangement
    (L : List Carrier) (M : List (Point R)) (p : Point R) (hp : away L p)
    (insideDrawn : ∀ a,a∈L→∃ q, drawn L q∧insideCarrier a q)
    (oneCentered : ∀ a b : Carrier,a∈L→b∈L→a.center=⟨0,0⟩→b.center=⟨0,0⟩→a=b)
    (u v w : Point R) (hu : RotationOf L M u) (hv : RotationOf L M v) (hw : RotationOf L M w)
    (vn : v≠Point.one) (wn : w≠Point.one) (vw : v≠w)
    (stable : ∀ x,ConnectedComponent (away L) p (turn u x)↔ConnectedComponent (away L) p x)
    (digon : twoBoundaryEdges (regularBoundary L M p))
    (bound : ∃ B : R,∀ q,ConnectedComponent (away L) p q→-B<q.x∧q.x<B∧-B<q.y∧q.y<B) :
    u=Point.one := by
  classical
  obtain ⟨a,b,ah,bh,only,cover⟩ := two_edges_controls_supports L M p digon
  have diff : a≠b := by
    intro e
    subst b
    have hf q (h : onFrontier (ConnectedComponent (away L) p) q) := (cover q h).elim id id
    exact bounded_single_carrier_impossible L p hp a ah.1 (insideDrawn a ah.1) hf (fun unb=>unb bound)
  have step (c d : Carrier) (hc : supports L M p c) (hd : supports L M p d)
      (cd : c≠d) (nz : c.center.x≠0∨c.center.y≠0)
      (hon : ∀ e,supports L M p e→e=c∨e=d)
      (cov : ∀ q,onFrontier (ConnectedComponent (away L) p) q→c.has q∨d.has q) : u=Point.one := by
    by_cases e : u=Point.one
    · exact e
    · have impos := no_origin_for_two_supports L M p v w hv hw vn wn vw c d hc nz hon
      exact False.elim (impos (bounded_nontrivial_stabilizer_has_origin L M p hp u hu e stable
        c d cd hc hd nz hon cov bound))
  by_cases aa : a.center.x≠0∨a.center.y≠0
  · exact step a b ah bh diff aa only cover
  · have bz : b.center.x≠0∨b.center.y≠0 := by
      by_cases q : b.center.x≠0∨b.center.y≠0
      · exact q
      · exfalso
        apply diff
        exact oneCentered a b ah.1 bh.1 (point_ext_rc _ _ (by grind) (by grind))
          (point_ext_rc _ _ (by grind) (by grind))
    exact step b a bh ah (fun e=>diff e.symm) bz
      (fun c h=>(only c h).symm) (fun q h=>(cover q h).symm)

#print axioms bounded_single_carrier_impossible
#print axioms bounded_digon_rotational_stabilizer_trivial_given_arrangement
end A359AllOrder
