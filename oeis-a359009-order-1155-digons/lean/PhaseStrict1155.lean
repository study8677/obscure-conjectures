import PhaseHigh1155

namespace Recovery1155
open IntCap Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
set_option maxRecDepth 1000000

theorem strictly_decreasing_phase1155 (a : Point F)
    (S : Covers N1155.seedBox (a.scalePow (N1155.seedScale:F)))
    (checked : ∀ j<1155,(phaseHighBox (j+1)).x.hi<(phaseHighBox j).x.lo)
    (u v : Nat) (uv : u<v) (vb : v≤1155) :
    (phaseValue a v).x<(phaseValue a u).x := by
  let H := (N1155.seedScale:F)
  have H0 : 0<H := pos_intCast_of_pos _ (by decide)
  have step (j : Nat) (jb : j<1155) : (phaseValue a (j+1)).x < (phaseValue a j).x := by
    have l := (phaseHighBox_sound a S j).1.1
    have r := (phaseHighBox_sound a S (j+1)).1.2
    have b := (castLE (F:=F) _ _ (show (phaseHighBox (j+1)).x.hi≤(phaseHighBox j).x.lo-1 by have := checked j jb;omega))
    rw [Ring.intCast_sub,Ring.intCast_one] at b
    change ((phaseHighBox j).x.lo:F)≤H*(phaseValue a j).x at l
    change H*(phaseValue a (j+1)).x≤((phaseHighBox (j+1)).x.hi:F) at r
    have C : H*(phaseValue a (j+1)).x<H*(phaseValue a j).x := by grind only
    by_cases h : (phaseValue a (j+1)).x<(phaseValue a j).x
    · exact h
    · have x := mul_nonneg (show 0≤H by grind only)
        (show 0≤(phaseValue a (j+1)).x-(phaseValue a j).x by grind only)
      grind only
  have go (v : Nat) (h : v≤1155) : ∀ u : Nat,u<v → (phaseValue a v).x<(phaseValue a u).x := by
    induction v with
    | zero => intro u hu;omega
    | succ v ih =>
      intro u huv
      by_cases eq : u=v
      · subst u;exact step v (by omega)
      · exact Std.lt_trans (step v (by omega)) (ih (by omega) u (by omega))
  exact go v vb u uv

#print axioms strictly_decreasing_phase1155
end Recovery1155
