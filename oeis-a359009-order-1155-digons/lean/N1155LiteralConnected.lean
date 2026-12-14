import N1155PathDigon
import CrescentConnected

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open N235 (point_ext sm sm_norm cmul_assoc cmul_one_right cmul_one_left cpow_add cpow_norm)
open Lean.Grind Std IntCap AwgnCompletion A359Topology
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

def IsLabel (i j : Nat) : Prop := i<j ∧ j<1155
noncomputable def chartPower (a : Point R) (i j : Nat) (v : Point R) : R :=
  chordPower a i j (chartBack a v)
def OnRegularVertex (a v : Point R) : Prop :=
  ∃ k<1155, chartBack a v=sm 2 (a.cpow k)
def GraphRegular (a v : Point R) : Prop :=
  ¬ OnRegularVertex a v ∧
  ∃ i j, IsLabel i j ∧ chartPower a i j v=0 ∧
    ∀ k l, IsLabel k l → chartPower a k l v=0 →
       chartPower a k l = chartPower a i j
def GraphAway (a v : Point R) : Prop :=
  ∀ i j, IsLabel i j → chartPower a i j v≠0

theorem prod_zero_iff {α : Type} (f : α→R) (L : List α) :
    (L.foldr (fun j v=>f j*v) 1 = 0) ↔ ∃ j∈L, f j=0 := by
  induction L with
  | nil => simp;grind
  | cons h t ih =>
    simp only [List.foldr_cons,List.mem_cons]
    constructor
    · intro hv
      have e : f h=0 ∨ List.foldr (fun j v=>f j*v) 1 t=0 := by grind
      rcases e with e|e
      · exact ⟨h,Or.inl rfl,e⟩
      · obtain ⟨j,hj,hz⟩ := ih.mp e
        exact ⟨j,Or.inr hj,hz⟩
    · rintro ⟨j,hj,hz⟩
      rcases hj with rfl|hj
      · grind
      · have q := ih.mpr ⟨j,hj,hz⟩
        grind

theorem mem_foreign_iff (i j : Nat) :
    (i,j)∈foreignLabels ↔ IsLabel i j ∧ (i,j)≠(0,22) ∧ (i,j)≠(214,1153) := by
  constructor
  · intro h
    have q := mem_foreign h
    exact ⟨⟨q.1,q.2.1⟩,q.2.2⟩
  · rintro ⟨⟨ij,jh⟩,A,B⟩
    unfold foreignLabels
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr jh, _root_.decide_eq_true ⟨ij,A,B⟩⟩,rfl⟩⟩

theorem foreignProd_zero_iff (a p : Point R) :
    foreignProd a p=0 ↔ OtherOnChart a p := by
  change foreignLabels.foldr (fun ij v=>chartPower a ij.1 ij.2 p * v) 1=0 ↔ _
  rw [prod_zero_iff]
  constructor
  · rintro ⟨⟨i,j⟩,h,g⟩
    have k := (mem_foreign_iff i j).mp h
    exact ⟨i,j,k.1.1,k.1.2,k.2.1,k.2.2,g⟩
  · rintro ⟨i,j,h,k,A,B,g⟩
    exact ⟨(i,j),(mem_foreign_iff i j).mpr ⟨⟨h,k⟩,A,B⟩,g⟩

theorem unorient_shift (w p : Point R) : (unorient w p).sub Point.one =
    (unorient w p).sub Point.one := rfl

theorem chart_powers_scaled (a p : Point R) (h : 0<(frame a).normSq) :
    (frame a).normSq * chartPower a 0 22 p = (data a).powerSmall p ∧
    (frame a).normSq * chartPower a 214 1153 p = (data a).powerLarge p := by
  let w := frame a
  let z := unorient w p
  have hz : orient w z = p := orient_unorient w p (by grind)
  have n := orient_norm w z
  have d := orient_distance w z
  rw [hz] at n d
  have eq1 := cancel_chart a p
  have eq2 := translate_compare (chartBack a p) (centerA a) (centerB a)
  change ((chartBack a p).sub (centerA a)).sub w = _ at eq2
  rw [eq1] at eq2
  constructor
  · change w.normSq * (((chartBack a p).sub (centerA a)).normSq-
       ((a.cpow 0).sub (a.cpow 22)).normSq)=p.x*p.x+p.y*p.y-w.normSq*((a.cpow 0).sub (a.cpow 22)).normSq
    rw [eq1]
    change p.x*p.x+p.y*p.y=w.normSq*z.normSq at n
    grind
  · change w.normSq * (((chartBack a p).sub (centerB a)).normSq-
       ((a.cpow 214).sub (a.cpow 1153)).normSq) =
       (p.x-w.normSq)*(p.x-w.normSq)+p.y*p.y-w.normSq*((a.cpow 214).sub (a.cpow 1153)).normSq
    rw [← eq2]
    change (p.x-w.normSq)*(p.x-w.normSq)+p.y*p.y=w.normSq*(z.sub w).normSq at d
    grind

theorem mul_zero_iff_of_ne (D x : R) (h : D≠0) : D*x=0 ↔ x=0 := by
  constructor
  · intro hx
    have hi := Field.mul_inv_cancel (a:=D) h
    grind
  · intro hx;grind

theorem chart_zero_iff (a p : Point R) (h : 0<(frame a).normSq) :
    (chartPower a 0 22 p=0 ↔ (data a).powerSmall p=0) ∧
    (chartPower a 214 1153 p=0 ↔ (data a).powerLarge p=0) := by
  obtain ⟨l,r⟩ := chart_powers_scaled a p h
  constructor
  · rw [← l]; exact (mul_zero_iff_of_ne _ _ (by grind)).symm
  · rw [← r]; exact (mul_zero_iff_of_ne _ _ (by grind)).symm

theorem away_iff (a p : Point R) (h : 0<(frame a).normSq) :
    GraphAway a p ↔ (data a).off (OtherOnChart a) p := by
  obtain ⟨l,r⟩ := chart_zero_iff a p h
  constructor
  · intro H
    refine ⟨fun e=>H 0 22 (by unfold IsLabel; decide) (l.mpr e),fun e=>H 214 1153 (by unfold IsLabel; decide) (r.mpr e),?_⟩
    rintro ⟨i,j,ij,jh,_,_,e⟩
    exact H i j ⟨ij,jh⟩ e
  · rintro ⟨hs,hb,ho⟩ i j ij h0
    by_cases s : (i,j)=(0,22)
    · cases s; exact hs (l.mp h0)
    · by_cases b : (i,j)=(214,1153)
      · cases b;exact hb (r.mp h0)
      · exact ho ⟨i,j,ij.1,ij.2,s,b,h0⟩

end N1155
