import AllOrderDigonCircleIntersection
import AllOrderDigonFrontier

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

structure Carrier where
  center : Point R
  rsq : R
  positive : 0 < rsq

noncomputable def Carrier.power (a : Carrier) := circlePower a.center a.rsq
def Carrier.has (a : Carrier) (p : Point R) : Prop := a.power p=0

theorem Carrier.ext_fields {a b : Carrier} (x : a.center=b.center) (y : a.rsq=b.rsq) : a=b := by
  cases a
  cases b
  simp_all

def drawn (L : List Carrier) (p : Point R) : Prop := ∃ a,a∈L ∧ a.has p
def away (L : List Carrier) (p : Point R) : Prop := ¬ drawn L p
def regular (L : List Carrier) (M : List (Point R)) (p : Point R) : Prop :=
  p∉M ∧ ∃ a,a∈L ∧ a.has p ∧ ∀ b,b∈L→b.has p→b=a

theorem finite_pair_cover (a b : Carrier) : ∃ T : List (Point R),∀ p,
    a≠b→a.has p→b.has p→p∈T := by
  classical
  by_cases d : a=b
  · exact ⟨[],fun _ h _ _=>False.elim (h d)⟩
  · by_cases h : ∃ p,a.has p∧b.has p
    · obtain ⟨p,ha,hb⟩ := h
      have ne : a.center≠b.center ∨ a.rsq≠b.rsq := by
        by_cases hc : a.center=b.center
        · exact Or.inr (fun k=>d (Carrier.ext_fields hc k))
        · exact Or.inl hc
      obtain ⟨z,H⟩ := circle_intersection_at_most_two a.center b.center p a.rsq b.rsq ne ha hb
      refine ⟨[p,z],fun q _ hx hy=>?_⟩
      rcases H q hx hy with e|e
      · simp [e]
      · simp [e]
    · exact ⟨[],fun p _ ha hb=>False.elim (h ⟨p,ha,hb⟩)⟩

noncomputable def pairCover (a b : Carrier) : List (Point R) := Classical.choose (finite_pair_cover a b)

theorem pairCover_spec (a b : Carrier) (p : Point R) :
    a≠b→a.has p→b.has p→p∈pairCover a b :=
  Classical.choose_spec (finite_pair_cover a b) p

noncomputable def exceptional (L : List Carrier) (M : List (Point R)) : List (Point R) :=
  M ++ L.flatMap (fun a=>L.flatMap (pairCover a))

theorem regular_if_not_exceptional (L : List Carrier) (M : List (Point R)) (p : Point R)
    (hp : drawn L p) (h : p∉exceptional L M) : regular L M p := by
  obtain ⟨a,am,ap⟩ := hp
  refine ⟨fun pm=>h (List.mem_append.mpr (Or.inl pm)),a,am,ap,?_⟩
  intro b bm bp
  by_cases e : b=a
  · exact e
  · exfalso
    apply h
    unfold exceptional
    refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨b,bm,?_⟩))
    exact List.mem_flatMap.mpr ⟨a,am,pairCover_spec b a p e bp ap⟩

theorem distinct_point_avoids_certain_box (p q : Point R) (he : p≠q) :
    ∃ r : R,0<r ∧ ¬ Near p q r := by
  by_cases ex : p.x=q.x
  · have ey : p.y≠q.y := fun k=>he (point_ext_rc _ _ ex k)
    by_cases h : p.y<q.y
    · exact ⟨q.y-p.y,by grind,by unfold Near;grind⟩
    · exact ⟨p.y-q.y,by grind,by unfold Near;grind⟩
  · by_cases h : p.x<q.x
    · exact ⟨q.x-p.x,by grind,by unfold Near;grind⟩
    · exact ⟨p.x-q.x,by grind,by unfold Near;grind⟩

theorem finite_list_discrete (p : Point R) (T : List (Point R)) :
    ∃ e : R,0<e ∧ ∀ q,puncturedBox p e q→q∉T := by
  induction T with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons b T ih =>
    obtain ⟨e,he,H⟩ := ih
    by_cases z : p=b
    · refine ⟨e,he,fun q qbox qm=>?_⟩
      exact (List.mem_cons.mp qm).elim (fun h=>qbox.2 (h.trans z.symm)) (H q qbox)
    · obtain ⟨d,hd,D⟩ := distinct_point_avoids_certain_box p b z
      obtain ⟨r,hr,r₁,r₂⟩ := radius_refine e d he hd
      refine ⟨r,hr,fun q qbox qm=>?_⟩
      have close : Near p q r := qbox.1
      rcases List.mem_cons.mp qm with ee|rest
      · subst q
        exact D (by unfold Near at *;grind)
      · exact H q ⟨by unfold Near at *;grind,qbox.2⟩ rest

theorem graph_locally_regular_except_point (L : List Carrier) (M : List (Point R)) (p : Point R) :
    ∃ e : R,0<e ∧ ∀ q,puncturedBox p e q→drawn L q→regular L M q := by
  obtain ⟨e,he,h⟩ := finite_list_discrete p (exceptional L M)
  exact ⟨e,he,fun q qr g=>regular_if_not_exceptional L M q g (h q qr)⟩

theorem graph_nonisolated (L : List Carrier) (p : Point R) (g : drawn L p)
    (e : R) (he : 0<e) : ∃ q,puncturedBox p e q ∧ drawn L q := by
  obtain ⟨a,am,ah⟩ := g
  obtain ⟨q,hq,k⟩ := circle_nonisolated a.center p a.rsq e a.positive he ah
  exact ⟨q,hq,a,am,k⟩

theorem circle_complement_open (a : Carrier) :
    BoxOpenIn (fun _=>True) (fun p=>¬ a.has p) := by
  apply (relOpen_iff_boxOpenIn _ _).mp
  intro p trivial hp x hx conv
  have cont := circlePower_cont a.center a.rsq
  have pos := positive_open (fun _=>True) a.power cont
  have neg := negative_open (fun _=>True) a.power cont
  change a.power p≠0 at hp
  by_cases h : 0<a.power p
  · obtain ⟨N,H⟩ := pos p trivial h x hx conv
    exact ⟨N,fun n hn=>by have q := H n hn;unfold Carrier.has;grind⟩
  · have l : a.power p<0 := by grind
    obtain ⟨N,H⟩ := neg p trivial l x hx conv
    exact ⟨N,fun n hn=>by have q := H n hn;unfold Carrier.has;grind⟩

theorem graph_complement_open (L : List Carrier) : BoxOpenIn (fun _=>True) (away L) := by
  induction L with
  | nil =>
    intro p _ _
    exact ⟨1,by grind,by simp [away,drawn]⟩
  | cons a L ih =>
    intro p _ hp
    have nh : ¬ a.has p := fun h=>hp ⟨a,by simp,h⟩
    have nt : away L p := fun ⟨b,hb,k⟩=>hp ⟨b,by simp [hb],k⟩
    obtain ⟨e,he,H⟩ := circle_complement_open a p trivial nh
    obtain ⟨d,hd,K⟩ := ih p trivial nt
    obtain ⟨r,hr,r₁,r₂⟩ := radius_refine e d he hd
    refine ⟨r,hr,fun q _ near ⟨b,bm,bh⟩=>?_⟩
    rcases List.mem_cons.mp bm with same|rest
    · subst b
      exact H q trivial (by unfold Near at *;grind) bh
    · exact K q trivial (by unfold Near at *;grind) ⟨b,rest,bh⟩

theorem circle_face_dense_regular
    (L : List Carrier) (M : List (Point R)) (anchor p : Point R)
    (hp : onFrontier (ConnectedComponent (away L) anchor) p) :
    BoxClosure (fun q=>regular L M q∧onFrontier (ConnectedComponent (away L) anchor) q) p := by
  classical
  have ho := graph_complement_open L
  have hA := component_set_open (away L) ho anchor
  have front : ∀ q,onFrontier (ConnectedComponent (away L) anchor) q→drawn L q :=
    fun q h=>Classical.byContradiction (fun g=>component_frontier_not_in_open_set _ ho _ _ h g)
  have disj : ∀ q,drawn L q→¬ ConnectedComponent (away L) anchor q :=
    fun q h g=>in_component_in_set g h
  exact dense_regular_frontier _ _ _ hA disj front (graph_nonisolated L)
    (fun a _=>graph_locally_regular_except_point L M a) p hp

#print axioms circle_face_dense_regular
end A359AllOrder
