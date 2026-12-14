import AWGNCompletionSquareRoot
import ProjectedCap

namespace A359Topology
open AwgnCompletion Lean.Grind
open Lean.Grind.OrderedRing
open IntCap (square_mono_nonneg)
local notation "R" => RatCompletion

noncomputable def root (x : R) : R := by
  classical
  exact if h : 0≤x then Classical.choose (nonnegative_real_is_square x h) else 0

theorem root_spec {x : R} (h : 0≤x) : 0≤root x ∧ root x*root x=x := by
  classical
  unfold root
  rw [dite_eq_left h]
  exact Classical.choose_spec (nonnegative_real_is_square x h)

theorem root_nonneg {x : R} (h : 0≤x) : 0≤root x := (root_spec h).1

theorem root_sq {x : R} (h : 0≤x) : root x*root x=x := (root_spec h).2

theorem square_lt_nonneg {a b : R} (ha : 0≤a) (h : a<b) : a*a<b*b := by
  have hp := AwgnFieldToolkit.mul_pos (show 0<b-a by grind) (show 0<b+a by grind)
  grind

theorem nonneg_square_le_iff {a b : R} (ha : 0≤a) (hb : 0≤b) :
    a*a≤b*b ↔ a≤b := by
  constructor
  · intro h
    by_cases h' : a≤b
    · exact h'
    · have q := square_lt_nonneg hb (show b<a by grind)
      grind
  · exact square_mono_nonneg a b ha

theorem nonneg_square_lt_iff {a b : R} (ha : 0≤a) (hb : 0≤b) :
    a*a<b*b ↔ a<b := by
  constructor
  · intro h
    by_cases t : a<b
    · exact t
    · have t' := square_mono_nonneg b a hb (by grind)
      grind
  · exact square_lt_nonneg ha

theorem root_pos {x : R} (h : 0<x) : 0<root x := by
  have g := root_spec (show 0≤x by grind)
  grind

theorem root_mono {a b : R} (ha : 0≤a) (h : a≤b) : root a≤root b := by
  have hb : 0≤b := by grind
  apply (nonneg_square_le_iff (root_nonneg ha) (root_nonneg hb)).mp
  rw [root_sq ha,root_sq hb]
  exact h

theorem root_compare {a x : R} (ha : 0≤a) (hx : 0≤x) :
    a≤root x ↔ a*a≤x := by
  rw [← nonneg_square_le_iff ha (root_nonneg hx),root_sq hx]

theorem root_compare_right {a x : R} (ha : 0≤a) (hx : 0≤x) :
    root x≤a ↔ x≤a*a := by
  rw [← nonneg_square_le_iff (root_nonneg hx) ha,root_sq hx]

theorem root_compare_lt {a x : R} (ha : 0≤a) (hx : 0≤x) :
    a<root x ↔ a*a<x := by
  rw [← nonneg_square_lt_iff ha (root_nonneg hx),root_sq hx]

theorem root_compare_right_lt {a x : R} (ha : 0≤a) (hx : 0≤x) :
    root x<a ↔ x<a*a := by
  rw [← nonneg_square_lt_iff (root_nonneg hx) ha,root_sq hx]

#print axioms root_spec
#print axioms root_mono
end A359Topology
