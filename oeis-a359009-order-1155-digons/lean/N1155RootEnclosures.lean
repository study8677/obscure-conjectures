import N1155HighChecks
import N235RootEnclosures

namespace N1155
open A359AllOrder IntCap Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem rootHighFromSeed (a : Point F)
    (ha : Covers seedBox (a.scalePow (seedScale:F))) (k : Nat) (hk : k≤1155) :
    Covers (highTable k) ((a.cpow k).scalePow (seedScale:F)) := by
  apply root_table_covers_of_recurrence seedScale (by decide) highTable a ?_ ?_ 1155 recurrenceChecked k hk
  · rw [rowZero]
    simp only [Covers,Contains,Point.one,Point.scalePow,Ring.intCast_zero]; grind only
  · rwa [firstRow]

theorem lowFromHigh (a : Point F) (k : Nat) (hk : k < 1155)
    (cover : Covers (highTable k) (a.scalePow (seedScale:F))) :
    Covers rootTable1155[k]! (a.scalePow (blockScale1155:F)) := by
  obtain ⟨X,Y⟩ := Bool.and_eq_true_iff.mp (refinementChecked k hk)
  obtain ⟨Xl,Xu⟩ := _root_.of_decide_eq_true X
  obtain ⟨Yl,Yu⟩ := _root_.of_decide_eq_true Y
  exact ⟨N235.rescaleBox (by decide) (by decide) Xl Xu cover.1,
         N235.rescaleBox (by decide) (by decide) Yl Yu cover.2⟩

#print axioms rootHighFromSeed
#print axioms lowFromHigh
end N1155
