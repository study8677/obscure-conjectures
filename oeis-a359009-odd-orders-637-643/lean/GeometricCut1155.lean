import ShellConcavity1155
import CutResidual1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

theorem geom_shell_cut (D : Nat→R) (lo hi r s sinSq : R) (t i : Nat) (u : Cut)
    (ih : i<t) (mon : ∀ a b,a≤b→b<t→D a≤D b)
    (cut : cutL u≤cutM u ∧ cutM u≤cutK u ∧ cutK u≤cutH u ∧ cutH u≤t)
    (left : cutL u=0 ∨ D (cutL u-1)<lo) (right : cutH u=t ∨ hi<D (cutH u))
    (middle : cutM u=cutK u ∨
      (0<shellGap1155 (D (cutM u)) r s sinSq ∧ 0<shellGap1155 (D (cutK u-1)) r s sinSq))
    (isLow : lo≤D i) (isHigh : D i≤hi) (wedge : shellGap1155 (D i) r s sinSq≤0) :
    (cutL u≤i∧i<cutM u) ∨ (cutK u≤i∧i<cutH u) := by
  have ll : cutL u≤i := by
    by_cases le : cutL u≤i
    · exact le
    · have w : i≤cutL u-1 := by omega
      have th : cutL u-1<t := by have := cut.1;have := cut.2.1;have := cut.2.2.1;have := cut.2.2.2;omega
      have h := mon i (cutL u-1) w th
      rcases left with z|z
      · omega
      · exact False.elim (by grind only)
  have rr : i<cutH u := by
    by_cases lt : i<cutH u
    · exact lt
    · have h := mon (cutH u) i (by omega) ih
      rcases right with z|z
      · omega
      · exact False.elim (by grind only)
  by_cases m : i<cutM u
  · exact Or.inl ⟨ll,m⟩
  · by_cases k : cutK u≤i
    · exact Or.inr ⟨k,rr⟩
    · rcases middle with z|⟨x,y⟩
      · omega
      · have d1 := mon (cutM u) i (by omega) ih
        have d2 := mon i (cutK u-1) (by omega)
          (by have := cut.2.2.1;have := cut.2.2.2;omega)
        have r0 := shell_gap_concave1155 _ _ _ _ _ _ (Std.le_trans d1 d2) d1 d2 x y
        exact False.elim (by grind only)

#print axioms geom_shell_cut
end Recovery1155
