import N1155ActualCrescent
import LiteralPathDigon

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind AwgnCompletion IntCap A359Topology A359IVT
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

def foreignLabels : List (Nat×Nat) :=
  (List.range 1155).flatMap fun i =>
    ((List.range 1155).filter fun j =>
      decide (i<j ∧ (i,j)≠(0,22) ∧ (i,j)≠(214,1153))).map fun j => (i,j)

theorem mem_foreign {i j : Nat} (h : (i,j)∈foreignLabels) :
    i<j ∧ j<1155 ∧ (i,j)≠(0,22) ∧ (i,j)≠(214,1153) := by
  unfold foreignLabels at h
  obtain ⟨k,_,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,he⟩ := List.mem_map.mp hh
  have e := List.mem_filter.mp hl
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩
  have p := _root_.of_decide_eq_true e.2
  exact ⟨p.1,List.mem_range.mp e.1,p.2.1,p.2.2⟩

noncomputable def foreignProd (a v : Point R) : R :=
   foreignLabels.foldr (fun (i,j) k=>chordPower a i j (chartBack a v)*k) 1

theorem prod_nonzero {α : Type} (f : α→R) (l : List α)
    (h : ∀ x∈l, f x≠0) :
    l.foldr (fun i y=>f i*y) 1 ≠ 0 := by
  induction l with
  | nil => simp; grind
  | cons x q qh =>
    have hx := h x (by simp)
    have H := qh (fun y hy=>h y (by simp [hy]))
    simp only [List.foldr_cons]
    grind

theorem foreignProd_clear (t : R) (hl : (lowerT:R)≤t) (hu : t≤(upperT:R))
    (u : (steer (denomT:R) t).normSq=1) (ord : (steer (denomT:R) t).cpow 1155=Point.one)
    (p : Point R) (h : (data (steer (denomT:R) t)).insideClosed p) :
    foreignProd (steer (denomT:R) t) p≠0 := by
  let a := steer (denomT:R) t
  unfold foreignProd
  apply prod_nonzero
  intro z hz
  obtain ⟨i,j⟩ := z
  have M := mem_foreign hz
  intro eq
  exact (cap_clear_chart t hl hu u ord p h) ⟨i,j,M.1,M.2.1,M.2.2.1,M.2.2.2,eq⟩

theorem chart_cont (a : Point R) (P : R→Point R) (hp : SegmentContinuous P) :
    SegmentContinuous (fun t=>chartBack a (P t)) := by
  let w := frame a
  have x1 := cont_sub (cont_mul (cont_const w.x) hp.1) (cont_mul (cont_const w.y) hp.2)
  have y1 := cont_add (cont_mul (cont_const w.y) hp.1) (cont_mul (cont_const w.x) hp.2)
  have cx := cont_add (cont_const (centerA a).x) (cont_mul x1 (cont_const (w.normSq)⁻¹))
  have cy := cont_add (cont_const (centerA a).y) (cont_mul y1 (cont_const (w.normSq)⁻¹))
  refine ⟨?_,?_⟩
  · simpa only [chartBack,unorient,Point.add,Field.div_eq_mul_inv,w] using cx
  · simpa only [chartBack,unorient,Point.add,Field.div_eq_mul_inv,w] using cy

theorem power_cont (a : Point R) (i j : Nat) (P : R→Point R)
    (hp : SegmentContinuous P) : SeqContinuous (fun t=>chordPower a i j (P t)) := by
  let C := (a.cpow i).add (a.cpow j)
  have h1 := cont_sub hp.1 (cont_const C.x)
  have h2 := cont_sub hp.2 (cont_const C.y)
  exact cont_sub (cont_add (cont_mul h1 h1) (cont_mul h2 h2)) (cont_const _)

theorem prod_cont {α : Type} (F : α→R→R) (l : List α)
    (h : ∀ x∈l,SeqContinuous (F x)) :
    SeqContinuous (fun t=> l.foldr (fun i y=>F i t*y) 1) := by
  induction l with
  | nil => exact cont_const 1
  | cons x q qh =>
    exact cont_mul (h x (by simp)) (qh (fun y hy=>h y (by simp [hy])))

theorem foreignProd_cont (a : Point R) (P : R→Point R) (hp : SegmentContinuous P) :
    SeqContinuous (fun t=>foreignProd a (P t)) := by
  unfold foreignProd
  apply prod_cont
  intro k hk
  obtain ⟨i,j⟩ := k
  exact power_cont a i j _ (chart_cont a P hp)

theorem regular_1155_has_literal_path_crescent :
    ∃ t : R, (lowerT:R)≤t ∧ t≤(upperT:R) ∧
      let a := steer (denomT:R) t
      let c := data a
      a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k, 0<k → k<1155 → a.cpow k≠Point.one) ∧
      ∃ p, c.inside p ∧
      (∀ q,PathIn (c.off (OtherOnChart a)) p q ↔ c.inside q) ∧
      PathEdgeOf (c.broadRegular (foreignProd a)) c.smallArc ∧
      PathEdgeOf (c.broadRegular (foreignProd a)) c.largeArc ∧
      c.smallArc ≠ c.largeArc ∧
      ∀ E, PathEdgeOf (c.broadRegular (foreignProd a)) E →
        (∀ q, E q → c.onFrontier q) → E=c.smallArc ∨ E=c.largeArc := by
  obtain ⟨t,p,lo,hi,u,o,prim,hp,comp,fr⟩ := actual_crescent_witness
  let a := steer (denomT:R) t
  let c := data a
  have hc := data_admissible a (seedBox_from_parameter t lo hi)
  obtain ⟨hs,hl,hd,he⟩ := exactly_two_boundary_paths c hc (foreignProd a)
    (foreignProd_cont a) (foreignProd_clear t lo hi u o)
  exact ⟨t,lo,hi,u,o,prim,p,hp,comp,hs,hl,hd,he⟩

#print axioms regular_1155_has_literal_path_crescent
end N1155
