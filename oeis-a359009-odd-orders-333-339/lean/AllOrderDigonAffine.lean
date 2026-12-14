import AllOrderDigonFaceTransport

namespace A359AllOrder
open Lean.Grind Std IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def PlaneContinuous (T : Point R→Point R) : Prop :=
  ∀ x p, SeqConvergesPoint x p→SeqConvergesPoint (fun n=>T (x n)) (T p)

structure AffineHomeo where
  to : Point R→Point R
  inv : Point R→Point R
  ti : ∀ p,to (inv p)=p
  it : ∀ p,inv (to p)=p
  ct : PlaneContinuous to
  ci : PlaneContinuous inv

def AffineHomeo.symm (T : AffineHomeo) : AffineHomeo :=
  ⟨T.inv,T.to,T.it,T.ti,T.ci,T.ct⟩
def AffineHomeo.image (T : AffineHomeo) (S : PlaneSet) : PlaneSet := fun p=>S (T.inv p)

theorem AffineHomeo.image_at (T : AffineHomeo) (S : PlaneSet) (p : Point R) :
    T.image S (T.to p) ↔ S p := by
  unfold AffineHomeo.image
  rw [T.it]

theorem AffineHomeo.undo (T : AffineHomeo) (S : PlaneSet) : T.symm.image (T.image S)=S := by
  funext p
  apply propext
  exact T.image_at S p

theorem AffineHomeo.image_neq (T : AffineHomeo) (A B : PlaneSet) (h : A≠B) :
    T.image A≠T.image B := by
  intro e
  apply h
  have q := congrArg T.symm.image e
  rwa [T.undo,T.undo] at q

theorem AffineHomeo.relOpen_pull (T : AffineHomeo) (S U : PlaneSet)
    (h : RelOpen (T.image S) U) : RelOpen S (fun p=>U (T.to p)) := by
  intro p hp hu x hx conv
  have hp' := (T.image_at S p).mpr hp
  exact h (T.to p) hp' hu (fun n=>T.to (x n))
    (fun n=>(T.image_at S (x n)).mpr (hx n)) (T.ct x p conv)

theorem AffineHomeo.connected_image (T : AffineHomeo) (S : PlaneSet) (h : Connected S) :
    Connected (T.image S) := by
  intro U V hU hV cover disj a b ha hb ua vb
  apply h (fun p=>U (T.to p)) (fun p=>V (T.to p))
    (T.relOpen_pull S U hU) (T.relOpen_pull S V hV)
    (fun p hp=>cover (T.to p) ((T.image_at S p).mpr hp))
    (fun p hp=>disj (T.to p) ((T.image_at S p).mpr hp))
    (T.inv a) (T.inv b) ha hb
  · rwa [T.ti]
  · rwa [T.ti]

theorem AffineHomeo.component_image (T : AffineHomeo) (S : PlaneSet) (x y : Point R)
    (h : ConnectedComponent S x y) : ConnectedComponent (T.image S) (T.to x) (T.to y) := by
  obtain ⟨C,hC,inc,hx,hy⟩ := h
  exact ⟨T.image C,T.connected_image C hC,fun p hp=>inc (T.inv p) hp,
    (T.image_at C x).mpr hx,(T.image_at C y).mpr hy⟩

theorem AffineHomeo.component_iff (T : AffineHomeo) (S : PlaneSet) (x y : Point R) :
    ConnectedComponent (T.image S) (T.to x) (T.to y) ↔ ConnectedComponent S x y := by
  refine ⟨?_,T.component_image S x y⟩
  intro h
  have q := T.symm.component_image (T.image S) _ _ h
  change ConnectedComponent (T.symm.image (T.image S)) (T.inv (T.to x)) (T.inv (T.to y)) at q
  rwa [T.undo,T.it,T.it] at q

theorem AffineHomeo.closure_image (T : AffineHomeo) (S : PlaneSet) (p : Point R) :
    BoxClosure S p → BoxClosure (T.image S) (T.to p) := by
  intro h
  obtain ⟨q,hq,x,y⟩ := (seqClosure_iff_boxClosure S p).mpr h
  apply (seqClosure_iff_boxClosure _ _).mp
  have conv := T.ct q p ⟨x,y⟩
  exact ⟨fun n=>T.to (q n),fun n=>(T.image_at S (q n)).mpr (hq n),conv.1,conv.2⟩

theorem AffineHomeo.frontier_image (T : AffineHomeo) (S : PlaneSet) (p : Point R) :
    onFrontier (T.image S) (T.to p) ↔ onFrontier S p := by
  constructor
  · intro h
    have k := T.symm.closure_image (T.image S) (T.to p) h.1
    change BoxClosure (T.symm.image (T.image S)) (T.inv (T.to p)) at k
    rw [T.undo,T.it] at k
    exact ⟨k,fun e=>h.2 ((T.image_at S p).mpr e)⟩
  · intro h
    exact ⟨T.closure_image S p h.1,fun e=>h.2 ((T.image_at S p).mp e)⟩


noncomputable def translateIso (v : Point R) : AffineHomeo where
  to := fun p=>p.add v
  inv := fun p=>p.sub v
  ti := fun p=>point_ext_rc _ _ (by grind [Point.add,Point.sub]) (by grind [Point.add,Point.sub])
  it := fun p=>point_ext_rc _ _ (by grind [Point.add,Point.sub]) (by grind [Point.add,Point.sub])
  ct := fun x p h=>⟨limit_add _ _ _ _ h.1 (limit_const _),limit_add _ _ _ _ h.2 (limit_const _)⟩
  ci := fun x p h=>⟨limit_sub _ _ _ _ h.1 (limit_const _),limit_sub _ _ _ _ h.2 (limit_const _)⟩

theorem translate_inj (v : Point R) : Function.Injective (fun p=>Point.add p v) := by
  intro p q h
  have e := congrArg (translateIso v).inv h
  exact ((translateIso v).it p).symm.trans (e.trans ((translateIso v).it q))

noncomputable def Carrier.translate (v : Point R) (C : Carrier) : Carrier :=
  ⟨C.center.add v,C.rsq,C.positive⟩

theorem Carrier.translate_inj (v : Point R) : Function.Injective (Carrier.translate v) := by
  intro a b e
  have X := congrArg Carrier.center e
  have Y := congrArg Carrier.rsq e
  change a.center.add v=b.center.add v at X
  change a.rsq=b.rsq at Y
  exact Carrier.ext_fields (A359AllOrder.translate_inj v X) Y

theorem Carrier.translate_power (v : Point R) (C : Carrier) (p : Point R) :
    (C.translate v).power (p.add v)=C.power p := by
  unfold Carrier.translate Carrier.power circlePower
  dsimp [Point.normSq,Point.sub,Point.add]
  grind

noncomputable def translateList (v : Point R) (L : List Carrier) : List Carrier :=
  L.map (Carrier.translate v)
noncomputable def translateMarks (v : Point R) (M : List (Point R)) : List (Point R) :=
  M.map (fun p=>p.add v)

theorem translated_drawn_iff (v : Point R) (L : List Carrier) (p : Point R) :
    drawn (translateList v L) (p.add v)↔drawn L p := by
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
    change (a.translate v).power (p.add v)=0 at h
    rw [a.translate_power] at h
    exact ⟨a,am,h⟩
  · rintro ⟨a,m,h⟩
    exact ⟨a.translate v,List.mem_map.mpr ⟨a,m,rfl⟩,by unfold Carrier.has at *;rwa [a.translate_power]⟩

theorem translated_regular_iff (v : Point R) (L : List Carrier) (M : List (Point R)) (p : Point R) :
    regular (translateList v L) (translateMarks v M) (p.add v)↔regular L M p := by
  have marks : p.add v∈translateMarks v M↔p∈M := by
    constructor
    · intro h
      obtain ⟨q,qm,e⟩ := List.mem_map.mp h
      exact translate_inj v e ▸ qm
    · exact fun h=>List.mem_map.mpr ⟨p,h,rfl⟩
  constructor
  · rintro ⟨mk,c,cm,hc,U⟩
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp cm
    have aP : a.has p := by unfold Carrier.has at *;rwa [a.translate_power] at hc
    refine ⟨fun h=>mk (marks.mpr h),a,am,aP,?_⟩
    intro b bm bp
    apply Carrier.translate_inj v
    apply U _ (List.mem_map.mpr ⟨b,bm,rfl⟩)
    unfold Carrier.has at *
    rwa [b.translate_power]
  · rintro ⟨mk,a,am,hA,U⟩
    refine ⟨fun h=>mk (marks.mp h),a.translate v,List.mem_map.mpr ⟨a,am,rfl⟩,?_,?_⟩
    · unfold Carrier.has at *;rwa [a.translate_power]
    · rintro b bm bp
      obtain ⟨d,dm,rfl⟩ := List.mem_map.mp bm
      unfold Carrier.has at bp
      rw [d.translate_power] at bp
      rw [U d dm bp]

theorem translate_away_image (v : Point R) (L : List Carrier) :
    (translateIso v).image (away L)=away (translateList v L) := by
  funext p
  apply propext
  have e := translated_drawn_iff v L ((translateIso v).inv p)
  change drawn (translateList v L) ((translateIso v).to ((translateIso v).inv p)) ↔ _ at e
  rw [(translateIso v).ti] at e
  exact not_congr e.symm

theorem translate_component_image (v : Point R) (L : List Carrier) (p : Point R) :
    (translateIso v).image (ConnectedComponent (away L) p)=
      ConnectedComponent (away (translateList v L)) (p.add v) := by
  funext q
  apply propext
  have E := (translateIso v).component_iff (away L) p ((translateIso v).inv q)
  rw [translate_away_image,(translateIso v).ti] at E
  exact E.symm

theorem translate_boundary_iff (v : Point R) (L : List Carrier) (M : List (Point R)) (p q : Point R) :
    regularBoundary (translateList v L) (translateMarks v M) (p.add v) (q.add v)↔
      regularBoundary L M p q := by
  have E := (translateIso v).frontier_image (ConnectedComponent (away L) p) q
  rw [translate_component_image] at E
  exact and_congr (translated_regular_iff v L M q) E

theorem edge_affine_image (T : AffineHomeo) (B E : PlaneSet)
    (h : boundaryEdgeOf B E) : boundaryEdgeOf (T.image B) (T.image E) := by
  obtain ⟨p,hp,U⟩ := h
  refine ⟨T.to p,(T.image_at _ _).mpr hp,?_⟩
  intro q
  have c := T.component_iff B p (T.inv q)
  rw [T.ti] at c
  exact (U (T.inv q)).trans c.symm

theorem edges_affine_image (T : AffineHomeo) (B : PlaneSet) (h : twoBoundaryEdges B) :
    twoBoundaryEdges (T.image B) := by
  obtain ⟨E,F,ne,ee,ff,U⟩ := h
  refine ⟨T.image E,T.image F,T.image_neq E F ne,edge_affine_image T B E ee,edge_affine_image T B F ff,?_⟩
  intro G e
  have q := edge_affine_image T.symm (T.image B) G e
  rw [T.undo] at q
  have idG : T.image (T.symm.image G)=G := T.symm.undo G
  rcases U _ q with a|b
  · exact Or.inl (idG.symm.trans (congrArg T.image a))
  · exact Or.inr (idG.symm.trans (congrArg T.image b))

theorem translated_two_edges_iff (v : Point R) (L : List Carrier) (M : List (Point R)) (p : Point R) :
    twoBoundaryEdges (regularBoundary (translateList v L) (translateMarks v M) (p.add v))↔
      twoBoundaryEdges (regularBoundary L M p) := by
  let T := translateIso v
  let B := regularBoundary L M p
  have eq : T.image B=regularBoundary (translateList v L) (translateMarks v M) (p.add v) := by
    funext q
    apply propext
    have h := translate_boundary_iff v L M p (T.inv q)
    change regularBoundary (translateList v L) (translateMarks v M) (p.add v) (T.to (T.inv q))↔B (T.inv q) at h
    rw [T.ti] at h
    exact h.symm
  rw [←eq]
  constructor
  · intro h
    have e := edges_affine_image T.symm _ h
    rwa [T.undo] at e
  · exact edges_affine_image T B

#print axioms translated_two_edges_iff
end A359AllOrder
