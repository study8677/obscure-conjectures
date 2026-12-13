import FastReducedBool

namespace A359009.ReducedBoolLabels
open Lean.Grind Std CanonicalRunReplay

def label (n a b l h e f : Nat) : Bool :=
  Nat.blt e f && (Nat.blt f n && (!(e == 0 && f == a) &&
    (!(e == b) || (Nat.blt f l || Nat.ble h f))))

theorem label_eq (n a b l h e f : Nat) :
    label n a b l h e f = decide (windowLabel n a b l h e f) := by
  apply Bool.eq_iff_iff.mpr
  change (label n a b l h e f = true) ↔ (decide (windowLabel n a b l h e f) = true)
  rw [decide_eq_true_eq]
  by_cases E : e=0 <;> simp [label,windowLabel,E]


theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a<b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq,decide_eq_true_eq]

theorem ble_decide (a b : Nat) : Nat.ble a b = decide (a≤b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq,decide_eq_true_eq]

theorem eq_decide (a b : Nat) : (a==b)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]

end A359009.ReducedBoolLabels
