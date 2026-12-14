import AllOrderDigonAction

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem component_connected (S : PlaneSet) (o : Point R) : Connected (ConnectedComponent S o) := by
  intro U V hU hV cover disj p q hp hq up vq
  obtain ⟨P,pC,ps,po,pp⟩ := hp
  obtain ⟨Q,qC,qs,qo,qq⟩ := hq
  have PC : ∀ z,P z→ConnectedComponent S o z :=
    fun z h=>⟨P,pC,ps,po,h⟩
  have QC : ∀ z,Q z→ConnectedComponent S o z :=
    fun z h=>⟨Q,qC,qs,qo,h⟩
  rcases cover o (PC o po) with u|v
  · exact qC U V (restrict_open QC hU) (restrict_open QC hV)
      (fun z h=>cover z (QC z h)) (fun z h=>disj z (QC z h)) o q qo qq u vq
  · exact pC U V (restrict_open PC hU) (restrict_open PC hV)
      (fun z h=>cover z (PC z h)) (fun z h=>disj z (PC z h)) p o pp po up v

theorem turn_center_equal (u v p : Point R) (hu : u.normSq=1)
    (nz : p.x≠0∨p.y≠0) (e : turn u p=turn v p) : u=v := by
  have C := congrArg (turn (conj u)) e
  rw [turn_undo u p hu,turn_assoc] at C
  have h := turn_fix_nonzero (turn (conj u) v) p nz C.symm
  have j := congrArg (turn u) h
  rw [turn_surj u v hu] at j
  have t : turn u Point.one=u := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.one]
  rwa [t,eq_comm] at j

theorem no_origin_for_two_supports (L : List Carrier) (M : List (Point R)) (p : Point R)
    (u v : Point R) (hu : RotationOf L M u) (hv : RotationOf L M v)
    (un : u≠Point.one) (vn : v≠Point.one) (uv : u≠v)
    (a b : Carrier) (ha : supports L M p a) (nz : a.center.x≠0∨a.center.y≠0)
    (honly : ∀ c,supports L M p c→c=a∨c=b) :
    ¬ ConnectedComponent (away L) p ⟨0,0⟩ := by
  intro z
  have U := honly _ (hu.support_forward p (hu.stable_if_contains_origin p z) a ha)
  have V := honly _ (hv.support_forward p (hv.stable_if_contains_origin p z) a ha)
  have ub : a.turn u=b := U.elim (fun e=>False.elim (un (turn_fix_nonzero u a.center nz (congrArg Carrier.center e)))) id
  have vb : a.turn v=b := V.elim (fun e=>False.elim (vn (turn_fix_nonzero v a.center nz (congrArg Carrier.center e)))) id
  exact uv (turn_center_equal u v a.center hu.unit nz (congrArg Carrier.center (ub.trans vb.symm)))

theorem bounded_nontrivial_stabilizer_has_origin
    (L : List Carrier) (M : List (Point R)) (p : Point R) (hp : away L p)
    (u : Point R) (hu : RotationOf L M u) (un : u≠Point.one)
    (stable : ∀ x,ConnectedComponent (away L) p (turn u x)↔ConnectedComponent (away L) p x)
    (a b : Carrier) (ab : a≠b) (ha : supports L M p a) (hb : supports L M p b)
    (nz : a.center.x≠0∨a.center.y≠0)
    (honly : ∀ c,supports L M p c→c=a∨c=b)
    (cover : ∀ q,onFrontier (ConnectedComponent (away L) p) q→a.has q∨b.has q)
    (bound : ∃ B : R,∀ q,ConnectedComponent (away L) p q→-B<q.x∧q.x<B∧-B<q.y∧q.y<B) :
    ConnectedComponent (away L) p ⟨0,0⟩ := by
  have ea := honly _ (hu.support_forward p stable a ha)
  have eb := honly _ (hu.support_forward p stable b hb)
  have abturn : a.turn u=b := ea.elim (fun e=>False.elim (un (turn_fix_nonzero u a.center nz (congrArg Carrier.center e)))) id
  have baturn : b.turn u=a := eb.elim id (fun A=>False.elim (ab (carrier_turn_injective u hu.unit (abturn.trans A.symm))))
  have f : turn u a.center=b.center := congrArg Carrier.center abturn
  have g : turn u b.center=a.center := congrArg Carrier.center baturn
  have order : turn u u=Point.one := by
    apply turn_fix_nonzero _ a.center nz
    rw [←turn_assoc,f,g]
  have half : u=⟨-1,0⟩ := turn_order_two u order un
  let A := ConnectedComponent (away L) p
  have hturn : ∀ q,A q→A (opposite q) := by
    intro q aq
    have h := (stable q).mpr aq
    rwa [half,turn_half] at h
  have bc : b.center=opposite a.center := by
    rw [← f,half,turn_half]
  have br : b.rsq=a.rsq := (congrArg Carrier.rsq abturn).symm
  have hf : ∀ q, BoxClosure A q → ¬ A q →
      (q.sub a.center).normSq=a.rsq ∨ (q.add a.center).normSq=a.rsq := by
    intro q cl nq
    rcases cover q ⟨cl,nq⟩ with ca|cb
    · left
      change (q.sub a.center).normSq-a.rsq=0 at ca
      grind
    · right
      change (q.sub b.center).normSq-b.rsq=0 at cb
      rw [bc,br] at cb
      grind [opposite,Point.normSq,Point.sub,Point.add]
  have zeroAvoid : ∀ q,A q→circlePower a.center a.rsq q≠0 := by
    intro q aq z
    exact in_component_in_set aq ⟨a,ha.1,z⟩
  exact bounded_halfturn_face_has_origin A p a.center a.rsq nz (component_own_point _ _ hp)
    (component_connected (away L) p) hturn zeroAvoid
    (component_set_open (away L) (graph_complement_open L) p) hf bound

#print axioms no_origin_for_two_supports
#print axioms bounded_nontrivial_stabilizer_has_origin
end A359AllOrder
