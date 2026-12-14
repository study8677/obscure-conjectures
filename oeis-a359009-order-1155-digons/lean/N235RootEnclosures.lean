import N235ConditionalClearance

namespace N235
open IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem cast_pow_int (p : Int) (k : Nat) : ((p^k : Int):F)=(p:F)^k := by
  induction k with
  | zero => rw [Int.pow_zero,Semiring.pow_zero,Ring.intCast_one]
  | succ k h => rw [Int.pow_succ,Semiring.pow_succ,Ring.intCast_mul,h]

theorem rescaleBox {a b : I} {x : F} {p q : Int}
    (hp : 0<p) (hq : 0<q)
    (hLow : q*b.lo ≤ p*a.lo) (hHigh : p*a.hi ≤ q*b.hi)
    (h : Contains a ((q:F)*x)) : Contains b ((p:F)*x) := by
  have hp' := pos_intCast_of_pos (R:=F) _ hp
  have hq' := pos_intCast_of_pos (R:=F) _ hq
  have hL := castLE (F:=F) _ _ hLow
  have hU := castLE (F:=F) _ _ hHigh
  simp only [Ring.intCast_mul] at hL hU
  have vL := mul_le_mul_of_nonneg_left h.1 (show (0:F)≤(p:F) by grind)
  have vU := mul_le_mul_of_nonneg_left h.2 (show (0:F)≤(p:F) by grind)
  exact ⟨cancel_pos_left hq' (by grind),cancel_pos_left hq' (by grind)⟩

end N235
