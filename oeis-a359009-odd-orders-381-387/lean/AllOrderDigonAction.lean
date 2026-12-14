import AllOrderDigonRotation

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

structure RotationOf (L : List Carrier) (M : List (Point R)) (u : Point R) : Prop where
  unit : u.normSq=1
  circles : ∀ a, a.turn u∈L ↔ a∈L
  marks : ∀ p,turn u p∈M ↔ p∈M

theorem carrier_turn_surj (u : Point R) (a : Carrier) (hu : u.normSq=1) :
    (a.turn (conj u)).turn u=a := by
  apply Carrier.ext_fields
  · exact turn_surj u a.center hu
  · rfl

theorem carrier_turn_undo (u : Point R) (a : Carrier) (hu : u.normSq=1) :
    (a.turn u).turn (conj u)=a := by
  apply Carrier.ext_fields
  · exact turn_undo u a.center hu
  · rfl

theorem RotationOf.reverse {L M u} (h : RotationOf L M u) : RotationOf L M (conj u) := by
  refine ⟨by rw [conj_norm,h.unit],?_,?_⟩
  · intro a
    have E := h.circles (a.turn (conj u))
    rw [carrier_turn_surj _ _ h.unit] at E
    exact E.symm
  · intro p
    have E := h.marks (turn (conj u) p)
    rw [turn_surj _ _ h.unit] at E
    exact E.symm

theorem RotationOf.drawn_forward {L M u} (h : RotationOf L M u) (p : Point R)
    (hp : drawn L p) : drawn L (turn u p) := by
  obtain ⟨a,am,ah⟩ := hp
  exact ⟨a.turn u,(h.circles a).mpr am,by unfold Carrier.has at *;rwa [turn_comp_power u h.unit]⟩

theorem RotationOf.away_iff {L M u} (h : RotationOf L M u) (p : Point R) :
    away L (turn u p) ↔ away L p := by
  constructor
  · exact fun no pos=>no (h.drawn_forward p pos)
  · intro no pos
    apply no
    have g := h.reverse.drawn_forward _ pos
    rwa [turn_undo u p h.unit] at g

theorem RotationOf.regular_forward {L M u} (h : RotationOf L M u) (p : Point R)
    (hp : regular L M p) : regular L M (turn u p) := by
  obtain ⟨m,a,am,ah,U⟩ := hp
  refine ⟨fun z=>m ((h.marks p).mp z),a.turn u,(h.circles a).mpr am,?_,?_⟩
  · unfold Carrier.has at *
    rwa [turn_comp_power u h.unit]
  · intro b bm bh
    have m' : b.turn (conj u)∈L := (h.reverse.circles b).mpr bm
    have h' : (b.turn (conj u)).has p := by
      unfold Carrier.has at *
      rw [← turn_undo u p h.unit,turn_comp_power (conj u) h.reverse.unit]
      exact bh
    have E := congrArg (Carrier.turn u) (U _ m' h')
    rwa [carrier_turn_surj u b h.unit] at E

theorem turn_connected (A : PlaneSet) (u : Point R) (hu : u.normSq=1) (hA : Connected A) :
    Connected (fun q=>A (turn (conj u) q)) := by
  intro U V hU hV cover disj p q pa qa up vq
  have pull {W : PlaneSet} (hW : RelOpen (fun q=>A (turn (conj u) q)) W) :
      RelOpen A (fun q=>W (turn u q)) := by
    intro b hb hw x hs cv
    refine hW (turn u b) ?_ hw (fun n=>turn u (x n)) ?_ (turn_cont u x b cv)
    · change A (turn (conj u) (turn u b))
      rwa [turn_undo u b hu]
    · intro n
      change A (turn (conj u) (turn u (x n)))
      rw [turn_undo u _ hu]
      exact hs n
  have cov : ∀ p,A p→U (turn u p)∨V (turn u p) := by
    intro b hb
    exact cover (turn u b) (by change A (turn (conj u) (turn u b)); rwa [turn_undo u b hu])
  have df : ∀ p,A p→U (turn u p)→V (turn u p)→False := by
    intro b hb
    exact disj (turn u b) (by change A (turn (conj u) (turn u b)); rwa [turn_undo u b hu])
  exact hA _ _ (pull hU) (pull hV) cov df (turn (conj u) p) (turn (conj u) q) pa qa
    (by rwa [turn_surj u p hu]) (by rwa [turn_surj u q hu])

theorem turn_component_forward (S : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (hS : ∀ p,S (turn u p)↔S p) (p q : Point R) (h : ConnectedComponent S p q) :
    ConnectedComponent S (turn u p) (turn u q) := by
  obtain ⟨A,conn,sub,ap,aq⟩ := h
  refine ⟨fun x=>A (turn (conj u) x),turn_connected A u hu conn,?_ ,?_,?_⟩
  · intro x hx
    have E := (hS (turn (conj u) x)).mpr (sub _ hx)
    rwa [turn_surj u x hu] at E
  · change A (turn (conj u) (turn u p))
    rwa [turn_undo u p hu]
  · change A (turn (conj u) (turn u q))
    rwa [turn_undo u q hu]

theorem turn_component_iff (S : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (hS : ∀ p,S (turn u p)↔S p) (p q : Point R) :
    ConnectedComponent S (turn u p) (turn u q) ↔ ConnectedComponent S p q := by
  refine ⟨?_,turn_component_forward S u hu hS p q⟩
  intro h
  have H (a : Point R) : S (turn (conj u) a)↔S a := by
    have E := hS (turn (conj u) a)
    rw [turn_surj u a hu] at E
    exact E.symm
  have g := turn_component_forward S (conj u) (by rw [conj_norm,hu]) H _ _ h
  rwa [turn_undo u p hu,turn_undo u q hu] at g

theorem stable_component_if_anchor_connected (S : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (hS : ∀ p,S (turn u p)↔S p) (a : Point R) (h : ConnectedComponent S a (turn u a)) :
    ∀ p,ConnectedComponent S a (turn u p)↔ConnectedComponent S a p := by
  intro p
  have E := turn_component_iff S u hu hS a p
  exact ⟨fun j=>E.mp (component_trans (component_symm h) j),fun j=>component_trans h (E.mpr j)⟩

theorem RotationOf.stable_if_contains_origin {L M u} (h : RotationOf L M u) (a : Point R)
    (z : ConnectedComponent (away L) a ⟨0,0⟩) :
    ∀ p,ConnectedComponent (away L) a (turn u p)↔ConnectedComponent (away L) a p := by
  apply stable_component_if_anchor_connected (away L) u h.unit h.away_iff a
  have g := turn_component_forward (away L) u h.unit h.away_iff a _ z
  rw [turn_keeps_origin] at g
  exact component_trans z (component_symm g)

theorem RotationOf.frontier_forward {L M u} (h : RotationOf L M u) (a p : Point R)
    (stable : ∀ q,ConnectedComponent (away L) a (turn u q) ↔ ConnectedComponent (away L) a q)
    (f : onFrontier (ConnectedComponent (away L) a) p) :
    onFrontier (ConnectedComponent (away L) a) (turn u p) := by
  have E := turn_closure _ u p h.unit f.1
  have eq : (fun q=>ConnectedComponent (away L) a (turn (conj u) q))=ConnectedComponent (away L) a := by
    funext q
    apply propext
    have v := stable (turn (conj u) q)
    rw [turn_surj u q h.unit] at v
    exact v.symm
  rw [eq] at E
  exact ⟨E,fun k=>f.2 ((stable p).mp k)⟩

theorem RotationOf.support_forward {L M u} (h : RotationOf L M u) (a : Point R)
    (stable : ∀ q,ConnectedComponent (away L) a (turn u q)↔ConnectedComponent (away L) a q)
    (b : Carrier) (s : supports L M a b) : supports L M a (b.turn u) := by
  obtain ⟨m,p,⟨rg,fr⟩,hp⟩ := s
  refine ⟨(h.circles b).mpr m,turn u p,⟨h.regular_forward p rg,h.frontier_forward a p stable fr⟩,?_⟩
  unfold Carrier.has at *
  rwa [turn_comp_power u h.unit]

#print axioms turn_component_iff
#print axioms RotationOf.support_forward
end A359AllOrder
