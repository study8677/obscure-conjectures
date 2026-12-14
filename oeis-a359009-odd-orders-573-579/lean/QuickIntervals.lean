import ShellInteger1155

namespace IntCap
open Recovery1155 Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

def I.mulNonnegLeft (a b : I) : I :=
  ⟨(if 0≤b.lo then a.lo else a.hi)*b.lo, (if 0≤b.hi then a.hi else a.lo)*b.hi⟩

def I.quickMul (a b : I) : I :=
  if 0≤a.lo then a.mulNonnegLeft b else if 0≤b.lo then b.mulNonnegLeft a else a.mul b

def I.quickSq (a : I) : I :=
  if 0≤a.lo then ⟨a.lo*a.lo,a.hi*a.hi⟩ else a.sq

def quickScale (k : Int) (a : I) : I :=
  if 0≤k then ⟨k*a.lo,k*a.hi⟩ else iscale k a

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem I.mulNonnegLeft_sound {a b : I} {x y : F} (ha : 0≤a.lo)
    (h : Contains a x) (g : Contains b y) : Contains (a.mulNonnegLeft b) (x*y) := by
  have a0 := nonneg_intCast_of_nonneg (R:=F) a.lo ha
  have x0 := Std.le_trans a0 h.1
  have xyL := mul_le_mul_of_nonneg_left g.1 x0
  have xyU := mul_le_mul_of_nonneg_left g.2 x0
  unfold Contains I.mulNonnegLeft
  constructor
  · by_cases b0 : 0≤b.lo
    · simp only [ite_eq_left b0,Ring.intCast_mul]
      exact Std.le_trans (mul_le_mul_of_nonneg_right h.1 (nonneg_intCast_of_nonneg _ b0)) xyL
    · simp only [ite_eq_right b0,Ring.intCast_mul]
      have N := neg_intCast_of_neg (R:=F) b.lo (by omega)
      have W := mul_le_mul_of_nonneg_right h.2 (show 0≤ -(b.lo:F) by grind only)
      grind only
  · by_cases b0 : 0≤b.hi
    · simp only [ite_eq_left b0,Ring.intCast_mul]
      exact Std.le_trans xyU (mul_le_mul_of_nonneg_right h.2 (nonneg_intCast_of_nonneg _ b0))
    · simp only [ite_eq_right b0,Ring.intCast_mul]
      have N := neg_intCast_of_neg (R:=F) b.hi (by omega)
      have W := mul_le_mul_of_nonneg_right h.1 (show 0≤ -(b.hi:F) by grind only)
      grind only

theorem I.quickMul_sound {a b : I} {x y : F} (h : Contains a x) (g : Contains b y) :
    Contains (a.quickMul b) (x*y) := by
  unfold I.quickMul
  split
  next a0 => exact I.mulNonnegLeft_sound a0 h g
  next _ =>
    split
    next b0 => simpa only [CommSemiring.mul_comm y x] using I.mulNonnegLeft_sound b0 g h
    next _ => exact I.mul_sound h g

theorem I.quickSq_sound {a : I} {x : F} (h : Contains a x) :
    Contains a.quickSq (x*x) := by
  unfold I.quickSq
  split
  next a0 =>
    have L := nonneg_intCast_of_nonneg (R:=F) a.lo a0
    have X := Std.le_trans L h.1
    have xLo := h.1
    have xHi := h.2
    have W := mul_nonneg (show 0≤x-(a.lo:F) by grind only) (show 0≤x+(a.lo:F) by grind only)
    have Y := mul_nonneg (show 0≤(a.hi:F)-x by grind only) (show 0≤(a.hi:F)+x by grind only)
    unfold Contains
    simp only [Ring.intCast_mul]
    grind only
  next _ => exact I.sq_sound h

theorem quickScale_sound (k : Int) {a : I} {x : F} (h : Contains a x) :
    Contains (quickScale k a) ((k:F)*x) := by
  unfold quickScale
  split
  next k0 =>
    have K := nonneg_intCast_of_nonneg (R:=F) k k0
    unfold Contains
    simp only [Ring.intCast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 K,mul_le_mul_of_nonneg_left h.2 K⟩
  next _ => exact iscale_sound k h

theorem quickScale_two (k x : F) (u : I) (C : Contains u (k*x)) :
    Contains (quickScale 2 u) (k*(2*x)) := by
  have h := quickScale_sound 2 C
  rw [Ring.intCast_ofNat] at h
  have eq : (2:F)*(k*x)=k*(2*x) := by grind only
  rwa [eq] at h

#print axioms I.quickMul_sound
#print axioms I.quickSq_sound
#print axioms quickScale_sound

end IntCap
