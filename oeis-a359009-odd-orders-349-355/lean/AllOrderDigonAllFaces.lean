import AllOrderDigonBoundedArrangement

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem carrier_exterior_connected (a : Carrier) : Connected (outsideCarrier a) := by
  have out : ∀ p,outsideBox (carrierBox a) p→outsideCarrier a p := by
    intro p h
    by_cases g : outsideCarrier a p
    · exact g
    · have n : (p.sub a.center).normSq≤a.rsq := by unfold outsideCarrier at g;grind
      have l := carrier_disk_strict_box a p n
      unfold outsideBox at h
      grind
  have unb (p : Point R) (hp : outsideCarrier a p) :
      unbounded (ConnectedComponent (outsideCarrier a) p) := by
    obtain ⟨K,kp,kc,ks,ku⟩ := outsideCarrier_has_unbounded_ray a p hp
    rintro ⟨B,H⟩
    exact ku ⟨B,fun q hq=>H q ⟨K,kc,ks,kp,hq⟩⟩
  intro U V ou ov cover disj p q hp hq up vq
  obtain ⟨K,kc,sub,kp,kq⟩ :=
    unique_unbounded_component _ _ out p q (unb p hp) (unb q hq)
  exact kc U V (restrict_open sub ou) (restrict_open sub ov) (fun q h=>cover q (sub q h))
    (fun q h=>disj q (sub q h)) p q kp kq up vq

theorem single_carrier_impossible
    (L : List Carrier) (p : Point R) (hp : away L p) (a : Carrier) (am : a∈L)
    (insideDrawn : ∃ q,drawn L q∧insideCarrier a q)
    (outsideDrawn : ∃ q,drawn L q∧outsideCarrier a q)
    (front : ∀ q,onFrontier (ConnectedComponent (away L) p) q→a.has q) : False := by
  classical
  let A := ConnectedComponent (away L) p
  have pa : A p := component_own_point _ p hp
  have ho := component_set_open (away L) (graph_complement_open L) p
  by_cases h : insideCarrier a p
  · obtain ⟨q,g,i⟩ := insideDrawn
    have sep : ∀ x,BoxClosure A x→¬ A x→¬ insideCarrier a x := by
      intro x cl n H
      have eq := front x ⟨cl,n⟩
      change (x.sub a.center).normSq-a.rsq=0 at eq
      unfold insideCarrier at H
      grind
    have b := contained_component_of_frontier_disjoint A _ ho sep p q pa
      ⟨_,insideCarrier_connected a,fun _ g=>g,h,i⟩
    exact in_component_in_set b g
  · have h' : outsideCarrier a p := by
      have ne : a.power p≠0 := fun z=>hp ⟨a,am,z⟩
      change (p.sub a.center).normSq-a.rsq≠0 at ne
      unfold insideCarrier at h
      unfold outsideCarrier
      grind
    obtain ⟨q,g,i⟩ := outsideDrawn
    have sep : ∀ x,BoxClosure A x→¬ A x→¬ outsideCarrier a x := by
      intro x cl n H
      have eq := front x ⟨cl,n⟩
      change (x.sub a.center).normSq-a.rsq=0 at eq
      unfold outsideCarrier at H
      grind
    have b := contained_component_of_frontier_disjoint A _ ho sep p q pa
      ⟨_,carrier_exterior_connected a,fun _ g=>g,h',i⟩
    exact in_component_in_set b g

theorem no_unbounded_digon_given_arrangement
    (L : List Carrier) (M : List (Point R)) (p : Point R) (hp : away L p)
    (insideDrawn : ∀ a,a∈L→∃ q, drawn L q∧insideCarrier a q)
    (outsideDrawn : ∀ a,a∈L→∃ q, drawn L q∧outsideCarrier a q)
    (oneCentered : ∀ a b : Carrier,a∈L→b∈L→a.center=⟨0,0⟩→b.center=⟨0,0⟩→a=b)
    (v w : Point R) (hv : RotationOf L M v) (hw : RotationOf L M w)
    (vn : v≠Point.one) (wn : w≠Point.one) (vw : v≠w)
    (digon : twoBoundaryEdges (regularBoundary L M p)) :
    ¬ unbounded (ConnectedComponent (away L) p) := by
  intro unb
  obtain ⟨a,b,ah,bh,only,cover⟩ := two_edges_controls_supports L M p digon
  have diff : a≠b := by
    intro e
    subst b
    have front q (h : onFrontier (ConnectedComponent (away L) p) q) := (cover q h).elim id id
    exact single_carrier_impossible L p hp a ah.1 (insideDrawn a ah.1) (outsideDrawn a ah.1) front
  have stabV := hv.stable_if_unbounded p unb
  have stabW := hw.stable_if_unbounded p unb
  have imposs (c d : Carrier) (ch : supports L M p c) (nz : c.center.x≠0∨c.center.y≠0)
      (hon : ∀ s,supports L M p s→s=c∨s=d) : False := by
    have cV := hon _ (hv.support_forward p stabV c ch)
    have cW := hon _ (hw.support_forward p stabW c ch)
    have rdV := cV.elim (fun e=>False.elim (vn (turn_fix_nonzero v c.center nz (congrArg Carrier.center e)))) id
    have rdW := cW.elim (fun e=>False.elim (wn (turn_fix_nonzero w c.center nz (congrArg Carrier.center e)))) id
    exact vw (turn_center_equal v w c.center hv.unit nz (congrArg Carrier.center (rdV.trans rdW.symm)))
  by_cases na : a.center.x≠0∨a.center.y≠0
  · exact imposs a b ah na only
  · have nb : b.center.x≠0∨b.center.y≠0 := by
      by_cases h : b.center.x≠0∨b.center.y≠0
      · exact h
      · exfalso
        exact diff (oneCentered a b ah.1 bh.1 (point_ext_rc _ _ (by grind) (by grind))
          (point_ext_rc _ _ (by grind) (by grind)))
    exact imposs b a bh nb (fun s h=>(only s h).symm)

#print axioms no_unbounded_digon_given_arrangement
end A359AllOrder
