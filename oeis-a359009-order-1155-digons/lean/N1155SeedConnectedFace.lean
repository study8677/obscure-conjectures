import N1155GraphSeed
import BoxTopology

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind Std IntCap AwgnCompletion A359Topology
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem chart_seq_cont (a : Point R) (x : Nat→Point R) (p : Point R)
    (h : SeqConvergesPoint x p) :
    SeqConvergesPoint (fun n=>chartBack a (x n)) (chartBack a p) := by
  let w := frame a
  have x1 := limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const w.x) h.1)
      (limit_mul _ _ _ _ (limit_const w.y) h.2)
  have y1 := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const w.y) h.1)
      (limit_mul _ _ _ _ (limit_const w.x) h.2)
  have cx := limit_add _ _ _ _ (limit_const (centerA a).x)
    (limit_mul _ _ _ _ x1 (limit_const (w.normSq)⁻¹))
  have cy := limit_add _ _ _ _ (limit_const (centerA a).y)
    (limit_mul _ _ _ _ y1 (limit_const (w.normSq)⁻¹))
  refine ⟨?_,?_⟩
  · simpa only [chartBack,unorient,Point.add,Field.div_eq_mul_inv,w] using cx
  · simpa only [chartBack,unorient,Point.add,Field.div_eq_mul_inv,w] using cy

theorem chartPower_scalar (a : Point R) (i j : Nat) : ScalarContinuous (chartPower a i j) := by
  intro x p h
  have c := chart_seq_cont a x p h
  let A := (a.cpow i).add (a.cpow j)
  have L := limit_sub _ _ _ _ c.1 (limit_const A.x)
  have Rr := limit_sub _ _ _ _ c.2 (limit_const A.y)
  exact limit_sub _ _ _ _
    (limit_add _ _ _ _ (limit_mul _ _ _ _ L L) (limit_mul _ _ _ _ Rr Rr))
    (limit_const ((a.cpow i).sub (a.cpow j)).normSq)

theorem prod_scalar {α : Type} (f : α→Point R→R) (L : List α)
    (h : ∀ i∈L, ScalarContinuous (f i)) :
    ScalarContinuous (fun t=>L.foldr (fun i z=>f i t*z) 1) := by
  induction L with
  | nil => exact fun _ _ _=>limit_const 1
  | cons i l ih => exact sc_mul (h i (by simp)) (ih (fun j q=>h j (by simp [q])))

theorem foreignProd_scalar (a : Point R) : ScalarContinuous (foreignProd a) := by
  unfold foreignProd
  apply prod_scalar
  intro k _
  exact chartPower_scalar a k.1 k.2

theorem component_mono {S T : PlaneSet} (h : ∀ p,S p→T p) {a b : Point R}
    (c : ConnectedComponent S a b) : ConnectedComponent T a b := by
  obtain ⟨C,cc,CS,ha,hb⟩ := c
  exact ⟨C,cc,fun p hp=>h p (CS p hp),ha,hb⟩

theorem graph_component_iff_cap (a p q : Point R) (hc : Admissible (data a))
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v) (hp : (data a).inside p) :
    ConnectedComponent (GraphAway a) p q ↔ (data a).inside q := by
  rw [← connected_component_is_crescent (data a) hc (OtherOnChart a) clear p q hp]
  have e : GraphAway a = (data a).off (OtherOnChart a) :=
    funext fun z=>propext (away_iff a z hc.dpos)
  rw [e]

theorem small_graph_edge (a p q : Point R) (hc : Admissible (data a))
    (hu : a.normSq=1) (outer : ∀ v,(data a).insideClosed v→4<(chartBack a v).normSq)
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (hp : (data a).smallArc p) :
    ConnectedComponent (GraphRegular a) p q ↔ (data a).smallArc q := by
  have br : ∀ v, (data a).insideClosed v → foreignProd a v≠0 := by
    intro v hv hz
    exact clear v hv ((foreignProd_zero_iff a v).mp hz)
  constructor
  · intro h
    apply (small_arc_connected_edge (data a) hc (foreignProd a) (foreignProd_scalar a) br p q hp).mp
    exact component_mono (fun z hz=>graphRegular_sub_broad a z hc clear hz) h
  · intro hq
    refine ⟨(data a).smallArc,connected_of_paths _ (left_arc_path (data a)),?_,hp,hq⟩
    exact fun z hz=>small_is_graphRegular a z hc hu outer clear hz

theorem large_graph_edge (a p q : Point R) (hc : Admissible (data a))
    (hu : a.normSq=1) (outer : ∀ v,(data a).insideClosed v→4<(chartBack a v).normSq)
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (hp : (data a).largeArc p) :
    ConnectedComponent (GraphRegular a) p q ↔ (data a).largeArc q := by
  have br : ∀ v, (data a).insideClosed v → foreignProd a v≠0 := by
    intro v hv hz
    exact clear v hv ((foreignProd_zero_iff a v).mp hz)
  constructor
  · intro h
    apply (large_arc_connected_edge (data a) hc (foreignProd a) (foreignProd_scalar a) br p q hp).mp
    exact component_mono (fun z hz=>graphRegular_sub_broad a z hc clear hz) h
  · intro hq
    refine ⟨(data a).largeArc,connected_of_paths _ (right_arc_path (data a)),?_,hp,hq⟩
    exact fun z hz=>large_is_graphRegular a z hc hu outer clear hz

def FrontierOf (C : PlaneSet) (p : Point R) : Prop := BoxClosure C p ∧ ¬ C p

def Bounded (C : PlaneSet) : Prop := ∃ B : R, ∀ p,C p→-B<p.x∧p.x<B∧-B<p.y∧p.y<B

def GraphFace (a : Point R) (C : PlaneSet) : Prop :=
  (∃ p, GraphAway a p ∧ ∀ q, C q ↔ ConnectedComponent (GraphAway a) p q) ∧
  Bounded C

def GraphDigon (a : Point R) (C : PlaneSet) : Prop :=
  GraphFace a C ∧ ∃ E₁ E₂,
    E₁≠E₂ ∧
    ConnectedEdgeOf (GraphRegular a) E₁ ∧ (∀ p,E₁ p→FrontierOf C p) ∧
    ConnectedEdgeOf (GraphRegular a) E₂ ∧ (∀ p,E₂ p→FrontierOf C p) ∧
    ∀ E, ConnectedEdgeOf (GraphRegular a) E→(∀ p,E p→FrontierOf C p)→E=E₁∨E=E₂

theorem cap_bounded (c : CapData) (hc : Admissible c) : Bounded c.inside := by
  let B := c.small + 1
  have hh := hc.hpos
  unfold CapData.h2 at hh
  have h0 := zsq_nonneg c.u
  have s0 : 0<c.small := by grind
  have Bp : 0<B := by dsimp [B];grind
  have BB := zsq_nonneg c.small
  have B2 : c.small<B*B := by dsimp [B];grind
  refine ⟨B,fun p hp=>?_⟩
  have hX : p.x*p.x<c.small := by have := zsq_nonneg p.y;have := hp.1;grind
  have hY : p.y*p.y<c.small := by have := zsq_nonneg p.x;have := hp.1;grind
  have strict (z : R) (h : z*z < B*B) : z < B := by
    by_cases q : z<B
    · exact q
    · have hh : B≤z := by grind
      have e := square_mono_nonneg B z (by grind) hh
      grind
  have z1 := strict p.x (by grind)
  have z2 := strict (-p.x) (by grind)
  have z3 := strict p.y (by grind)
  have z4 := strict (-p.y) (by grind)
  grind

theorem cap_unit_chart (t : R) (lo : (lowerT:R)≤t) (hi : t≤(upperT:R))
    (v : Point R) (hv : (data (steer (denomT:R) t)).insideClosed v) :
    4<(chartBack (steer (denomT:R) t) v).normSq := by
  let a := steer (denomT:R) t
  let z := chartBack a v
  let D : R := (A359AllOrder.blockScale1155:R)
  have h := physical_covers a v (seedBox_from_parameter t lo hi) hv
  have hx := h.1.1
  change (A359AllOrder.physicalCap1155.x.lo:R)≤D*z.x at hx
  have lb : 2*A359AllOrder.blockScale1155 < A359AllOrder.physicalCap1155.x.lo := by decide +kernel
  have lb' := castLT _ _ lb
  have e : ((2:Int):R) = (2:R) := Ring.intCast_ofNat 2
  simp only [Ring.intCast_mul,e] at lb'
  have d0 : 0<D := pos_intCast_of_pos _ (by decide)
  have zp : 2<z.x := cancel_positive_lt d0 (by change D*2<D*z.x;grind)
  have sq := mul_pos (show 0<z.x-2 by grind) (show 0<z.x+2 by grind)
  have yy := zsq_nonneg z.y
  change 4<z.normSq
  unfold Point.normSq
  grind

theorem seed_graph_digon (t : R) (lo : (lowerT:R)≤t) (hi : t≤(upperT:R))
    (u : (steer (denomT:R) t).normSq=1) (ord : (steer (denomT:R) t).cpow 1155=Point.one)
    :
    let a := steer (denomT:R) t
    GraphDigon a (data a).inside := by
  let a := steer (denomT:R) t
  let c := data a
  have H := seedBox_from_parameter t lo hi
  have hc := data_admissible a H
  have cl : ∀ v,c.insideClosed v→¬OtherOnChart a v := fun v => cap_clear_chart t lo hi u ord v
  have outer : ∀ v,c.insideClosed v→4<(chartBack a v).normSq := fun v h=>cap_unit_chart t lo hi v h
  have hs : ∀ v,c.smallArc v→GraphRegular a v :=
    fun v h=>small_is_graphRegular a v hc u outer cl h
  have hl : ∀ v,c.largeArc v→GraphRegular a v :=
    fun v h=>large_is_graphRegular a v hc u outer cl h
  obtain ⟨a₀,ha₀⟩ := cap_inside_nonempty c hc
  have ha0 : GraphAway a a₀ := by
    apply (away_iff a a₀ hc.dpos).mpr
    have cl' : c.insideClosed a₀ := ⟨by have := ha₀.1;grind,by have := ha₀.2;grind⟩
    exact ⟨by unfold CapData.powerSmall;have := ha₀.1;grind,
      by unfold CapData.powerLarge;have := ha₀.2;grind,cl a₀ cl'⟩
  let p₁ : Point R := ⟨c.left 0,0⟩
  let p₂ : Point R := ⟨c.right 0,0⟩
  have hp₁ : c.smallArc p₁ := ⟨by have := hc.hpos;grind,rfl⟩
  have hp₂ : c.largeArc p₂ := ⟨by have := hc.hpos;grind,rfl⟩
  have smallFront : ∀ v,c.smallArc v→FrontierOf c.inside v := by
    intro v hv
    obtain ⟨s,_⟩ := smallArc_frontier c hc v hv
    exact ⟨(seqClosure_iff_boxClosure _ _).mp s.1,s.2⟩
  have largeFront : ∀ v,c.largeArc v→FrontierOf c.inside v := by
    intro v hv
    obtain ⟨s,_⟩ := largeArc_frontier c hc v hv
    exact ⟨(seqClosure_iff_boxClosure _ _).mp s.1,s.2⟩
  refine ⟨⟨⟨a₀,ha0,fun b=>(graph_component_iff_cap a a₀ b hc cl ha₀).symm⟩,cap_bounded c hc⟩,
    c.smallArc,c.largeArc,?_,⟨p₁,hs p₁ hp₁,fun b=>(small_graph_edge a p₁ b hc u outer cl hp₁).symm⟩,
    smallFront,⟨p₂,hl p₂ hp₂,fun b=>(large_graph_edge a p₂ b hc u outer cl hp₂).symm⟩,largeFront,?_⟩
  · intro eq
    have r : c.largeArc p₁ := eq ▸ hp₁
    have x := small_boundary_signs c hc p₁ hp₁
    have y := large_boundary_signs c hc p₁ r
    grind
  · intro E hE hF
    obtain ⟨v,hv,e⟩ := hE
    have ev := (e v).mpr (connected_refl _ _ hv)
    obtain ⟨clos,notin⟩ := hF v ev
    have H := closed_no_interior_classify c hc v
      ((crescent_closure c hc v).mp ((seqClosure_iff_boxClosure _ _).mpr clos)) notin
    rcases H with small|large|corn
    · exact Or.inl (funext fun q=>propext ((e q).trans (small_graph_edge a v q hc u outer cl small)))
    · exact Or.inr (funext fun q=>propext ((e q).trans (large_graph_edge a v q hc u outer cl large)))
    · have f := corner_powers c v corn
      have broad := graphRegular_sub_broad a v hc cl hv
      rcases broad with k|k|k <;> grind

theorem one_bounded_literal_face_1155 :
    ∃ t : R, (lowerT:R)≤t ∧ t≤(upperT:R) ∧
      let a := steer (denomT:R) t
      a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k,0<k→k<1155→a.cpow k≠Point.one) ∧ GraphDigon a (data a).inside := by
  obtain ⟨t,l,h,u,o,p⟩ := primitive_regular_witness
  exact ⟨t,l,h,u,o,p,seed_graph_digon t l h u o⟩

#print axioms one_bounded_literal_face_1155
end N1155
