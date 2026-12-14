import CrescentFrontier

namespace A359Topology
open AwgnCompletion A359IVT Lean.Grind IntCap
local notation "R" => RatCompletion

def CapData.smallArc (c : CapData) (p : Point R) :=
  p.y*p.y<c.h2 ∧ p.x=c.left p.y

def CapData.largeArc (c : CapData) (p : Point R) :=
  p.y*p.y<c.h2 ∧ p.x=c.right p.y

def CapData.corners (c : CapData) (p : Point R) :=
  p.y*p.y=c.h2 ∧ p.x=c.u

theorem small_boundary_signs (c : CapData) (hc : Admissible c) (p : Point R)
    (h : c.smallArc p) : c.powerSmall p=0 ∧ 0<c.powerLarge p := by
  have yd := slice_data c hc p.y (by have := h.1;grind)
  have t := root_sq yd.1
  have s := slice_left_strict c hc p.y h.1
  have e := cut_power_difference c p.x p.y
  have eq : p.x*p.x+p.y*p.y=c.small := by
    rw [h.2]; unfold CapData.left;grind
  have g := AwgnFieldToolkit.mul_pos hc.dpos (show 0<c.u-p.x by rw [h.2];grind)
  unfold CapData.powerSmall CapData.powerLarge
  grind

theorem large_boundary_signs (c : CapData) (hc : Admissible c) (p : Point R)
    (h : c.largeArc p) : c.powerLarge p=0 ∧ c.powerSmall p<0 := by
  have yd := slice_data c hc p.y (by have := h.1;grind)
  have t := root_sq yd.2.1
  have s := slice_strict_nonempty c hc p.y h.1
  have e := cut_power_difference c p.x p.y
  have eq : (p.x-c.d)*(p.x-c.d)+p.y*p.y=c.big := by
    rw [h.2]; unfold CapData.right;grind
  have xu : p.x<c.u := by
    have h' : (c.d-c.u)*(c.d-c.u)<c.big-p.y*p.y := by
      have ec := cut_power_difference c c.u p.y
      have hy := h.1
      unfold CapData.h2 at hy
      grind
    have dz : 0≤c.d-c.u := by have := hc.dpos;have := hc.uneg;grind
    have Q := (root_compare_lt dz yd.2.1).mpr h'
    rw [h.2];unfold CapData.right
    grind
  have g := AwgnFieldToolkit.mul_pos hc.dpos (show 0<c.u-p.x by grind)
  unfold CapData.powerSmall CapData.powerLarge
  grind

theorem closed_no_interior_classify (c : CapData) (hc : Admissible c)
    (p : Point R) (h : c.insideClosed p) (hN : ¬c.inside p) :
    c.smallArc p ∨ c.largeArc p ∨ c.corners p := by
  have ws := (weak_slice c hc p.x p.y).mp h
  by_cases strict : p.y*p.y<c.h2
  · by_cases hl : p.x=c.left p.y
    · exact Or.inl ⟨strict,hl⟩
    · by_cases hr : p.x=c.right p.y
      · exact Or.inr (Or.inl ⟨strict,hr⟩)
      · exact False.elim (hN ((strict_slice c hc _ _).mpr
          ⟨strict,by have := ws.2.1;grind,by have := ws.2.2;grind⟩))
  · have hy : p.y*p.y=c.h2 := by have := ws.1;grind
    have data := slice_data c hc p.y ws.1
    have eq := root_sq data.1
    have ul : c.left p.y=c.u := by
      have ha : (-c.u)*(-c.u)=c.small-p.y*p.y := by
        rw [hy]; unfold CapData.h2;grind
      have u0 : 0≤ -c.u := by have := hc.uneg;grind
      have q := root_nonneg data.1
      have e1 := (nonneg_square_le_iff q u0).mp (by grind : root (c.small-p.y*p.y)*root (c.small-p.y*p.y)≤(-c.u)*(-c.u))
      have e2 := (nonneg_square_le_iff u0 q).mp (by grind : (-c.u)*(-c.u)≤root (c.small-p.y*p.y)*root (c.small-p.y*p.y))
      unfold CapData.left
      grind
    have hxu : p.x≤c.u := weak_x_le_u c hc _ _ h.1 h.2
    exact Or.inr (Or.inr ⟨hy,by have h' := ws.2.1;rw [ul] at h';grind⟩)

theorem left_arc_path (c : CapData) (p q : Point R)
    (hp : c.smallArc p) (hq : c.smallArc q) : PathIn c.smallArc p q := by
  let Y := root c.h2
  have hH : 0<c.h2 := by
    have g:=zsq_nonneg p.y
    have := hp.1
    grind
  have hY := root_pos hH
  have eq := root_sq (show 0≤c.h2 by grind)
  have bound {y : R} (h : y*y<c.h2) : -Y<y ∧ y<Y := by
    by_cases hy : 0≤y
    · have h' := (nonneg_square_lt_iff hy (show 0≤Y by grind)).mp (by rwa [eq])
      grind
    · have h' := (nonneg_square_lt_iff (show 0≤-y by grind) (show 0≤Y by grind)).mp
        (by rw [eq];grind)
      grind
  have bp := bound hp.1
  have bq := bound hq.1
  let y := lerp p.y q.y
  have yc : SeqContinuous y := lerp_cont _ _
  refine ⟨fun t => ⟨c.left (y t),y t⟩,⟨cont_comp (f:=c.left) (g:=y) c.left_cont yc,yc⟩,?_,?_,?_⟩
  · have q0 : y 0=p.y := by dsimp [y,lerp];grind
    change (⟨c.left (y 0),y 0⟩ : Point R)=p
    rw [q0,← hp.2]
  · have q1 : y 1=q.y := by dsimp [y,lerp];grind
    change (⟨c.left (y 1),y 1⟩ : Point R)=q
    rw [q1,← hq.2]
  · intro t h0 h1
    have z := lerp_bounds p.y q.y t (-Y) Y h0 h1 bp.1 bq.1 bp.2 bq.2
    refine ⟨?_,rfl⟩
    rw [← eq]
    by_cases h : 0≤y t
    · exact square_lt_nonneg h z.2
    · have a := square_lt_nonneg (show 0≤-y t by grind) (show -y t<Y by exact (by have := z.1;grind))
      grind

theorem right_arc_path (c : CapData) (p q : Point R)
    (hp : c.largeArc p) (hq : c.largeArc q) : PathIn c.largeArc p q := by
  have h1 : c.smallArc (⟨c.left p.y,p.y⟩:Point R) := ⟨hp.1,rfl⟩
  have h2 : c.smallArc (⟨c.left q.y,q.y⟩:Point R) := ⟨hq.1,rfl⟩
  obtain ⟨P,hP,h₀,h₁,hi⟩ := left_arc_path c _ _ h1 h2
  refine ⟨fun t=>⟨c.right (P t).y,(P t).y⟩,⟨cont_comp (f:=c.right) (g:=fun t=>(P t).y) c.right_cont hP.2,hP.2⟩,?_,?_,?_⟩
  · change (⟨c.right (P 0).y,(P 0).y⟩ : Point R)=p
    rw [h₀];change (⟨c.right p.y,p.y⟩ : Point R)=p
    rw [← hp.2]
  · change (⟨c.right (P 1).y,(P 1).y⟩ : Point R)=q
    rw [h₁];change (⟨c.right q.y,q.y⟩ : Point R)=q
    rw [← hq.2]
  · intro t ht hu
    exact ⟨(hi t ht hu).1,rfl⟩

#print axioms closed_no_interior_classify
#print axioms left_arc_path
#print axioms right_arc_path
end A359Topology
