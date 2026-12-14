import N1155SeedConnectedFace

namespace N1155
open Lean.Grind Std IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def PlaneContinuous (T : Point R→Point R) : Prop :=
  ∀ x p, SeqConvergesPoint x p→SeqConvergesPoint (fun n=>T (x n)) (T p)

structure Homeo where
  to : Point R→Point R
  inv : Point R→Point R
  ti : ∀ p,to (inv p)=p
  it : ∀ p,inv (to p)=p
  ct : PlaneContinuous to
  ci : PlaneContinuous inv

def Homeo.symm (T : Homeo) : Homeo :=
  ⟨T.inv,T.to,T.it,T.ti,T.ci,T.ct⟩
def Homeo.image (T : Homeo) (S : PlaneSet) : PlaneSet := fun p=>S (T.inv p)

theorem Homeo.image_at (T : Homeo) (S : PlaneSet) (p : Point R) :
    T.image S (T.to p) ↔ S p := by
  unfold Homeo.image
  rw [T.it]

theorem Homeo.undo (T : Homeo) (S : PlaneSet) : T.symm.image (T.image S)=S := by
  funext p
  apply propext
  exact T.image_at S p

theorem Homeo.image_neq (T : Homeo) (A B : PlaneSet) (h : A≠B) :
    T.image A≠T.image B := by
  intro e
  apply h
  have q := congrArg T.symm.image e
  rwa [T.undo,T.undo] at q

theorem Homeo.relOpen_pull (T : Homeo) (S U : PlaneSet)
    (h : RelOpen (T.image S) U) : RelOpen S (fun p=>U (T.to p)) := by
  intro p hp hu x hx conv
  have hp' := (T.image_at S p).mpr hp
  exact h (T.to p) hp' hu (fun n=>T.to (x n))
    (fun n=>(T.image_at S (x n)).mpr (hx n)) (T.ct x p conv)

theorem Homeo.connected_image (T : Homeo) (S : PlaneSet) (h : Connected S) :
    Connected (T.image S) := by
  intro U V hU hV cover disj a b ha hb ua vb
  apply h (fun p=>U (T.to p)) (fun p=>V (T.to p))
    (T.relOpen_pull S U hU) (T.relOpen_pull S V hV)
    (fun p hp=>cover (T.to p) ((T.image_at S p).mpr hp))
    (fun p hp=>disj (T.to p) ((T.image_at S p).mpr hp))
    (T.inv a) (T.inv b) ha hb
  · rwa [T.ti]
  · rwa [T.ti]

theorem Homeo.component_image (T : Homeo) (S : PlaneSet) (x y : Point R)
    (h : ConnectedComponent S x y) : ConnectedComponent (T.image S) (T.to x) (T.to y) := by
  obtain ⟨C,hC,inc,hx,hy⟩ := h
  exact ⟨T.image C,T.connected_image C hC,fun p hp=>inc (T.inv p) hp,
    (T.image_at C x).mpr hx,(T.image_at C y).mpr hy⟩

theorem Homeo.component_iff (T : Homeo) (S : PlaneSet) (x y : Point R) :
    ConnectedComponent (T.image S) (T.to x) (T.to y) ↔ ConnectedComponent S x y := by
  refine ⟨?_,T.component_image S x y⟩
  intro h
  have q := T.symm.component_image (T.image S) _ _ h
  change ConnectedComponent (T.symm.image (T.image S)) (T.inv (T.to x)) (T.inv (T.to y)) at q
  rwa [T.undo,T.it,T.it] at q

theorem Homeo.closure_image (T : Homeo) (S : PlaneSet) (p : Point R) :
    BoxClosure S p → BoxClosure (T.image S) (T.to p) := by
  intro h
  obtain ⟨q,hq,x,y⟩ := (seqClosure_iff_boxClosure S p).mpr h
  apply (seqClosure_iff_boxClosure _ _).mp
  have conv := T.ct q p ⟨x,y⟩
  exact ⟨fun n=>T.to (q n),fun n=>(T.image_at S (q n)).mpr (hq n),conv.1,conv.2⟩

theorem Homeo.frontier_image (T : Homeo) (S : PlaneSet) (p : Point R) :
    FrontierOf (T.image S) (T.to p) ↔ FrontierOf S p := by
  constructor
  · intro h
    have k := T.symm.closure_image (T.image S) (T.to p) h.1
    change BoxClosure (T.symm.image (T.image S)) (T.inv (T.to p)) at k
    rw [T.undo,T.it] at k
    exact ⟨k,fun e=>h.2 ((T.image_at S p).mpr e)⟩
  · intro h
    exact ⟨T.closure_image S p h.1,fun e=>h.2 ((T.image_at S p).mp e)⟩

structure ArrangementSymmetry (a : Point R) extends Homeo where
  off : ∀ p,GraphAway a (to p)↔GraphAway a p
  reg : ∀ p,GraphRegular a (to p)↔GraphRegular a p
  bounded : ∀ S, Bounded S→Bounded (toHomeo.image S)

theorem ArrangementSymmetry.symmetric_sets {a : Point R} (T : ArrangementSymmetry a) :
    T.toHomeo.image (GraphAway a)=GraphAway a ∧
    T.toHomeo.image (GraphRegular a)=GraphRegular a := by
  constructor <;> funext p <;> apply propext
  · change GraphAway a (T.inv p) ↔ GraphAway a p
    have h := (T.off (T.inv p)).symm
    rwa [T.ti] at h
  · change GraphRegular a (T.inv p) ↔ GraphRegular a p
    have h := (T.reg (T.inv p)).symm
    rwa [T.ti] at h

theorem ArrangementSymmetry.edge_image {a : Point R} (T : ArrangementSymmetry a)
    (E : PlaneSet) (h : ConnectedEdgeOf (GraphRegular a) E) :
    ConnectedEdgeOf (GraphRegular a) (T.toHomeo.image E) := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨T.to p,(T.reg p).mpr hp,fun q=>?_⟩
  have m := T.toHomeo.component_iff (GraphRegular a) p (T.inv q)
  rw [(T.symmetric_sets).2,T.ti] at m
  exact (h (T.inv q)).trans m.symm

def ArrangementSymmetry.symmS {a : Point R} (T : ArrangementSymmetry a)
    (invB : ∀ S,Bounded S→Bounded (T.toHomeo.symm.image S)) :
    ArrangementSymmetry a where
  toHomeo := T.toHomeo.symm
  off := fun p => by
    have h := (T.off (T.inv p)).symm
    rwa [T.ti] at h
  reg := fun p => by
    have h := (T.reg (T.inv p)).symm
    rwa [T.ti] at h
  bounded := invB

theorem ArrangementSymmetry.face_image {a : Point R} (T : ArrangementSymmetry a)
    (C : PlaneSet) (h : GraphFace a C) : GraphFace a (T.toHomeo.image C) := by
  obtain ⟨⟨p,hp,h⟩,B⟩ := h
  refine ⟨⟨T.to p,(T.off p).mpr hp,fun q=>?_⟩,T.bounded C B⟩
  have m := T.toHomeo.component_iff (GraphAway a) p (T.inv q)
  rw [(T.symmetric_sets).1,T.ti] at m
  exact (h (T.inv q)).trans m.symm

theorem ArrangementSymmetry.digon_image {a : Point R} (T : ArrangementSymmetry a)
    (invB : ∀ S,Bounded S→Bounded (T.toHomeo.symm.image S))
    (C : PlaneSet) (h : GraphDigon a C) : GraphDigon a (T.toHomeo.image C) := by
  obtain ⟨F,E₁,E₂,D,H₁,J₁,H₂,J₂,Q⟩ := h
  let U := T.symmS invB
  have edgeFront {E : PlaneSet} (H : ∀ p,E p→FrontierOf C p) :
      ∀ q,T.toHomeo.image E q→FrontierOf (T.toHomeo.image C) q := by
    intro q hq
    have r := (T.toHomeo.frontier_image C (T.inv q)).mpr (H (T.inv q) hq)
    rwa [T.ti] at r
  refine ⟨T.face_image C F,T.toHomeo.image E₁,T.toHomeo.image E₂,T.toHomeo.image_neq E₁ E₂ D,
    T.edge_image E₁ H₁,edgeFront J₁,T.edge_image E₂ H₂,edgeFront J₂,?_⟩
  intro E hE hF
  have front : ∀ p,U.toHomeo.image E p→FrontierOf C p := by
    intro p hp
    exact (T.toHomeo.frontier_image C p).mp (hF (T.to p) hp)
  have q := Q (U.toHomeo.image E) (U.edge_image E hE) front
  rcases q with q|q
  · left
    have z := congrArg T.toHomeo.image q
    change T.toHomeo.image (T.toHomeo.symm.image E)=_ at z
    have u := T.toHomeo.symm.undo E
    change T.toHomeo.image (T.toHomeo.symm.image E)=E at u
    rwa [u] at z
  · right
    have z := congrArg T.toHomeo.image q
    change T.toHomeo.image (T.toHomeo.symm.image E)=_ at z
    have u := T.toHomeo.symm.undo E
    change T.toHomeo.image (T.toHomeo.symm.image E)=E at u
    rwa [u] at z

#print axioms ArrangementSymmetry.digon_image
end N1155
