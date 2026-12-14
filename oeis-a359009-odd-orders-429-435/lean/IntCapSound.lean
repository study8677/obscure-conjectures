import IntCap

namespace IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def Contains (a : I) (x : F) : Prop := (a.lo:F) ≤ x ∧ x ≤ (a.hi:F)

theorem castLE (a b : Int) (h : a ≤ b) : (a:F) ≤ (b:F) := by
  have hh := nonneg_intCast_of_nonneg (R:=F) (b-a) (by omega)
  rw [Ring.intCast_sub] at hh
  grind

theorem I.add_sound {a b : I} {x y : F} (h : Contains a x) (g : Contains b y) :
    Contains (a.add b) (x+y) := by
  unfold Contains I.add at *
  rw [Ring.intCast_add,Ring.intCast_add]
  grind

theorem I.neg_sound {a : I} {x : F} (h : Contains a x) :
    Contains a.neg (-x) := by
  unfold Contains I.neg at *
  rw [Ring.intCast_neg,Ring.intCast_neg]
  grind

theorem I.sub_sound {a b : I} {x y : F} (h : Contains a x) (g : Contains b y) :
    Contains (a.sub b) (x-y) := by
  unfold I.sub
  rw [Ring.sub_eq_add_neg]
  exact I.add_sound h (I.neg_sound g)

theorem lowLE (a b : Int) : ((min a b : Int):F) ≤ (a:F) ∧
    ((min a b : Int):F) ≤ (b:F) :=
  ⟨castLE _ _ (by omega),castLE _ _ (by omega)⟩

theorem highGE (a b : Int) : (a:F) ≤ ((max a b : Int):F) ∧
    (b:F) ≤ ((max a b : Int):F) :=
  ⟨castLE _ _ (by omega),castLE _ _ (by omega)⟩

theorem mul_between {a b : I} {x y L U : F} (h : Contains a x) (g : Contains b y)
    (h1 : L ≤ (a.lo:F)*(b.lo:F)) (h2 : L ≤ (a.lo:F)*(b.hi:F))
    (h3 : L ≤ (a.hi:F)*(b.lo:F)) (h4 : L ≤ (a.hi:F)*(b.hi:F))
    (g1 : (a.lo:F)*(b.lo:F) ≤ U) (g2 : (a.lo:F)*(b.hi:F) ≤ U)
    (g3 : (a.hi:F)*(b.lo:F) ≤ U) (g4 : (a.hi:F)*(b.hi:F) ≤ U) :
    L ≤ x*y ∧ x*y ≤ U := by
  obtain ⟨a1,a2⟩ := h
  obtain ⟨b1,b2⟩ := g
  have left : L ≤ (a.lo:F)*y ∧ (a.lo:F)*y ≤ U := by
    by_cases hp : 0 ≤ (a.lo:F)
    · have h := mul_le_mul_of_nonneg_left b1 hp
      have g := mul_le_mul_of_nonneg_left b2 hp
      grind
    · have hn : 0 ≤ -(a.lo:F) := by grind
      have h := mul_le_mul_of_nonneg_left b1 hn
      have g := mul_le_mul_of_nonneg_left b2 hn
      grind
  have right : L ≤ (a.hi:F)*y ∧ (a.hi:F)*y ≤ U := by
    by_cases hp : 0 ≤ (a.hi:F)
    · have h := mul_le_mul_of_nonneg_left b1 hp
      have g := mul_le_mul_of_nonneg_left b2 hp
      grind
    · have hn : 0 ≤ -(a.hi:F) := by grind
      have h := mul_le_mul_of_nonneg_left b1 hn
      have g := mul_le_mul_of_nonneg_left b2 hn
      grind
  by_cases hp : 0 ≤ y
  · have h := mul_le_mul_of_nonneg_right a1 hp
    have g := mul_le_mul_of_nonneg_right a2 hp
    grind
  · have hn : 0 ≤ -y := by grind
    have h := mul_le_mul_of_nonneg_right a1 hn
    have g := mul_le_mul_of_nonneg_right a2 hn
    grind

theorem I.mul_sound {a b : I} {x y : F} (h : Contains a x) (g : Contains b y) :
    Contains (a.mul b) (x*y) := by
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  have l1 := lowLE (F:=F) p q
  have l2 := lowLE (F:=F) r s
  have L := lowLE (F:=F) (min p q) (min r s)
  have h1 := highGE (F:=F) p q
  have h2 := highGE (F:=F) r s
  have U := highGE (F:=F) (max p q) (max r s)
  apply mul_between h g
  all_goals first
    | change ((min (min p q) (min r s) : Int):F) ≤ _
    | change _ ≤ ((max (max p q) (max r s) : Int):F)
  all_goals dsimp [p,q,r,s] at *
  all_goals simp only [Ring.intCast_mul] at *
  all_goals grind

theorem I.up_sound {a : I} {x : F} (h : Contains a x) :
    Contains a.up ((scale:F)*x) := by
  have hs : 0 ≤ (scale:F) :=
    nonneg_intCast_of_nonneg (R:=F) scale (by decide)
  unfold Contains I.up
  rw [Ring.intCast_mul,Ring.intCast_mul]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hs,mul_le_mul_of_nonneg_left h.2 hs⟩

theorem I.sq_sound {a : I} {x : F} (h : Contains a x) :
    Contains a.sq (x*x) := by
  obtain ⟨L,U⟩ := h
  have high := highGE (F:=F) (a.lo*a.lo) (a.hi*a.hi)
  simp only [Ring.intCast_mul] at high
  have high' : x*x ≤ ((max (a.lo*a.lo) (a.hi*a.hi) : Int):F) := by
    by_cases q : 0 ≤ x
    · have p := mul_nonneg (show 0 ≤ (a.hi:F)-x by grind) (show 0 ≤ (a.hi:F)+x by grind)
      grind
    · have p := mul_nonneg (show 0 ≤ x-(a.lo:F) by grind) (show 0 ≤ -(a.lo:F)-x by grind)
      grind
  unfold Contains I.sq
  refine ⟨?_,high'⟩
  split
  next =>
    rw [Ring.intCast_zero]
    by_cases q : 0 ≤ x
    · exact mul_nonneg q q
    · exact mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  next hbr =>
    have lw := lowLE (F:=F) (a.lo*a.lo) (a.hi*a.hi)
    simp only [Ring.intCast_mul] at lw
    by_cases q : a.lo ≤ 0
    · have aa : a.hi < 0 := by omega
      have hh := neg_intCast_of_neg (R:=F) a.hi aa
      have p := mul_nonneg (show 0 ≤ (a.hi:F)-x by grind) (show 0 ≤ -(a.hi:F)-x by grind)
      grind
    · have aa : 0 < a.lo := by omega
      have hh := pos_intCast_of_pos (R:=F) a.lo aa
      have p := mul_nonneg (show 0 ≤ x-(a.lo:F) by grind) (show 0 ≤ (a.lo:F)+x by grind)
      grind

theorem I.strict_sound {a : I} {x : F} (h : Contains a x)
    (g : a.strict = true) : x ≠ 0 := by
  obtain ⟨L,U⟩ := h
  simp only [I.strict,Bool.or_eq_true,decide_eq_true_eq] at g
  rcases g with g | g
  · have hh := neg_intCast_of_neg (R:=F) a.hi g
    grind
  · have hh := pos_intCast_of_pos (R:=F) a.lo g
    grind

#print axioms Contains
#print axioms castLE
#print axioms I.add_sound
#print axioms I.neg_sound
#print axioms I.sub_sound
#print axioms lowLE
#print axioms highGE
#print axioms mul_between
#print axioms I.mul_sound
#print axioms I.up_sound
#print axioms I.sq_sound
#print axioms I.strict_sound

end IntCap
