import CompletionRoot

namespace A359Topology
open AwgnCompletion Lean.Grind
open Lean.Grind.OrderedRing
open IntCap (zsq_nonneg square_mono_nonneg)
local notation "R" => RatCompletion

structure CapData where
  d : R
  r : R
  Rbig : R

noncomputable def CapData.u (c : CapData) : R := (c.d+c.r-c.Rbig)/2
def CapData.small (c : CapData) : R := c.d*c.r
def CapData.big (c : CapData) : R := c.d*c.Rbig
noncomputable def CapData.h2 (c : CapData) : R := c.small-c.u*c.u
noncomputable def CapData.left (c : CapData) (y : R) : R := -root (c.small-y*y)
noncomputable def CapData.right (c : CapData) (y : R) : R := c.d-root (c.big-y*y)

structure Admissible (c : CapData) : Prop where
  dpos : 0<c.d
  uneg : c.u<0
  hpos : 0<c.h2

theorem cap_u_id (c : CapData) : 2*c.u=c.d+c.r-c.Rbig := by
  unfold CapData.u
  grind

theorem cut_power_difference (c : CapData) (x y : R) :
    (x-c.d)*(x-c.d)+y*y-c.big-(x*x+y*y-c.small)=2*c.d*(c.u-x) := by
  have h := cap_u_id c
  unfold CapData.big CapData.small
  grind

theorem weak_x_le_u (c : CapData) (hc : Admissible c) (x y : R)
    (ha : x*x+y*y≤c.small) (hb : c.big≤(x-c.d)*(x-c.d)+y*y) : x≤c.u := by
  have hd := cut_power_difference c x y
  by_cases h : x≤c.u
  · exact h
  · have hp := AwgnFieldToolkit.mul_pos hc.dpos (show 0<x-c.u by grind)
    grind

theorem strict_x_lt_u (c : CapData) (hc : Admissible c) (x y : R)
    (ha : x*x+y*y<c.small) (hb : c.big<(x-c.d)*(x-c.d)+y*y) : x<c.u := by
  have hd := cut_power_difference c x y
  by_cases h : x<c.u
  · exact h
  · have hp := AwgnFieldToolkit.mul_nonneg (show 0≤c.d by have := hc.dpos;grind)
      (show 0≤x-c.u by grind)
    grind

theorem small_lt_big (c : CapData) (hc : Admissible c) : c.small<c.big := by
  have he := cap_u_id c
  have hu := hc.uneg
  have h : 0<c.Rbig-c.r := by have := hc.dpos;grind
  have hf := AwgnFieldToolkit.mul_pos hc.dpos h
  unfold CapData.small CapData.big
  grind

theorem slice_data (c : CapData) (hc : Admissible c) (y : R) (h : y*y≤c.h2) :
    0≤c.small-y*y ∧ 0≤c.big-y*y ∧ c.left y≤c.u ∧ c.right y≤c.u := by
  have u0 := hc.uneg
  have d0 := hc.dpos
  have hp := zsq_nonneg c.u
  have big := small_lt_big c hc
  have a : 0≤c.small-y*y := by unfold CapData.h2 at h;grind
  have b : 0≤c.big-y*y := by grind
  have e := cut_power_difference c c.u y
  have t : c.u*c.u+y*y≤c.small := by unfold CapData.h2 at h;grind
  have q : (c.d-c.u)*(c.d-c.u)≤c.big-y*y := by grind
  have L := (root_compare (a:=-c.u) (show 0≤ -c.u by grind) a).mpr (by grind)
  have U := (root_compare (a:=c.d-c.u) (show 0≤c.d-c.u by grind) b).mpr q
  unfold CapData.left CapData.right
  grind

theorem slice_left_strict (c : CapData) (hc : Admissible c) (y : R)
    (h : y*y<c.h2) : c.left y<c.u := by
  have s := slice_data c hc y (by grind)
  have u0 := hc.uneg
  have L := (root_compare_lt (a:=-c.u) (show 0≤ -c.u by grind) s.1).mpr
    (by unfold CapData.h2 at h;grind)
  unfold CapData.left
  grind

theorem slice_strict_nonempty (c : CapData) (hc : Admissible c) (y : R)
    (h : y*y<c.h2) : c.left y<c.right y := by
  have s := slice_data c hc y (by grind)
  have l := slice_left_strict c hc y h
  have d0 := hc.dpos
  have u0 := hc.uneg
  have eq := root_sq s.1
  have eq' : (c.left y)*(c.left y)+y*y=c.small := by unfold CapData.left;grind
  have t := cut_power_difference c (c.left y) y
  have p0 := AwgnFieldToolkit.mul_pos d0 (show 0<c.u-c.left y by grind)
  have re : c.big-y*y < (c.d-c.left y)*(c.d-c.left y) := by grind
  have p := (root_compare_right_lt (a:=c.d-c.left y)
    (show 0≤c.d-c.left y by grind) s.2.1).mpr re
  unfold CapData.right
  grind

theorem strict_slice (c : CapData) (hc : Admissible c) (x y : R) :
    (x*x+y*y<c.small ∧ c.big<(x-c.d)*(x-c.d)+y*y) ↔
      y*y<c.h2 ∧ c.left y<x ∧ x<c.right y := by
  have d0 := hc.dpos
  have u0 := hc.uneg
  constructor
  · intro h
    have xu := strict_x_lt_u c hc x y h.1 h.2
    have xx := square_mono_nonneg (-c.u) (-x) (by grind) (by grind)
    have yy : y*y<c.h2 := by unfold CapData.h2;grind
    have s := slice_data c hc y (by grind)
    have left := (root_compare_lt (a:=-x) (show 0≤-x by grind) s.1).mpr (by grind)
    have right := (root_compare_right_lt (a:=c.d-x) (show 0≤c.d-x by grind) s.2.1).mpr (by grind)
    unfold CapData.left CapData.right
    exact ⟨yy,by grind,by grind⟩
  · intro h
    have s := slice_data c hc y (by grind : y*y≤c.h2)
    have xn : x<0 := by have := s.2.2.2;grind
    have hl := h.2.1
    have hr := h.2.2
    unfold CapData.left at hl
    unfold CapData.right at hr
    have left := (root_compare_lt (a:=-x) (show 0≤-x by grind) s.1).mp (by grind)
    have right := (root_compare_right_lt (a:=c.d-x) (show 0≤c.d-x by grind) s.2.1).mp (by grind)
    exact ⟨by grind,by grind⟩

theorem weak_slice (c : CapData) (hc : Admissible c) (x y : R) :
    (x*x+y*y≤c.small ∧ c.big≤(x-c.d)*(x-c.d)+y*y) ↔
      y*y≤c.h2 ∧ c.left y≤x ∧ x≤c.right y := by
  have d0 := hc.dpos
  have u0 := hc.uneg
  constructor
  · intro h
    have xu := weak_x_le_u c hc x y h.1 h.2
    have xx := square_mono_nonneg (-c.u) (-x) (by grind) (by grind)
    have yy : y*y≤c.h2 := by unfold CapData.h2;grind
    have s := slice_data c hc y yy
    have left := (root_compare (a:=-x) (show 0≤-x by grind) s.1).mpr (by grind)
    have right := (root_compare_right (a:=c.d-x) (show 0≤c.d-x by grind) s.2.1).mpr (by grind)
    unfold CapData.left CapData.right
    exact ⟨yy,by grind,by grind⟩
  · intro h
    have s := slice_data c hc y h.1
    have xn : x<0 := by have := s.2.2.2;grind
    have hl := h.2.1
    have hr := h.2.2
    unfold CapData.left at hl
    unfold CapData.right at hr
    have left := (root_compare (a:=-x) (show 0≤-x by grind) s.1).mp (by grind)
    have right := (root_compare_right (a:=c.d-x) (show 0≤c.d-x by grind) s.2.1).mp (by grind)
    exact ⟨by grind,by grind⟩

#print axioms strict_slice
#print axioms weak_slice

end A359Topology
