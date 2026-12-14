import PhaseBlockClearance
namespace A359AllOrder
open IntCap Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

def rootLiftPower (d : Int) (a : V) : V :=
  ⟨⟨d*a.x.lo,d*a.x.hi⟩,⟨d*a.y.lo,d*a.y.hi⟩⟩

def rootNextCheck (d : Int) (table : Nat→V) (k : Nat) : Bool :=
  phaseBoxWithin ((table k).cmul (table 1)) (rootLiftPower d (table (k+1)))

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem cancel_mul_positive_local (w x y : F) (hw : 0<w) (h : w*x≤w*y) : x≤y := by
  by_cases h0 : x≤y
  · exact h0
  · have v := mul_pos hw (show 0<x-y by grind)
    grind only

theorem rootLiftPower_sound (d : Int) (dp : 0<d) (a : V) (x : Point F)
    (h : Covers (rootLiftPower d a) (x.scalePow (d:F))) :
    Covers a x := by
  have dp' : 0<(d:F) := pos_intCast_of_pos _ dp
  obtain ⟨⟨lx,ux⟩,⟨ly,uy⟩⟩ := h
  change ((d*a.x.lo:Int):F)≤(d:F)*x.x at lx
  change (d:F)*x.x≤((d*a.x.hi:Int):F) at ux
  change ((d*a.y.lo:Int):F)≤(d:F)*x.y at ly
  change (d:F)*x.y≤((d*a.y.hi:Int):F) at uy
  rw [Ring.intCast_mul] at lx ux ly uy
  exact ⟨⟨cancel_mul_positive_local _ _ _ dp' lx,cancel_mul_positive_local _ _ _ dp' ux⟩,
    ⟨cancel_mul_positive_local _ _ _ dp' ly,cancel_mul_positive_local _ _ _ dp' uy⟩⟩

theorem rootNextCheck_sound (d : Int) (dp : 0<d) (table : Nat→V) (base : Point F)
    (hh : Covers (table 1) (base.scalePow (d:F))) (k : Nat)
    (hk : Covers (table k) ((base.cpow k).scalePow (d:F)))
    (check : rootNextCheck d table k=true) :
    Covers (table (k+1)) ((base.cpow (k+1)).scalePow (d:F)) := by
  have h := V.cmul_sound hk hh
  rw [Point.scalePow_cmul] at h
  have r := phaseBoxWithin_sound check h
  apply rootLiftPower_sound d dp
  have eqAux (p : Point F) :
      Point.scalePow ((d:F)*(d:F)) p=(p.scalePow (d:F)).scalePow (d:F) := by
    cases p with
    | mk x y =>
      simp only [Point.scalePow]
      congr 1 <;> grind only
  have eq : (Point.scalePow ((d:F)*(d:F)) ((base.cpow k).cmul base))=
      (((base.cpow (k+1)).scalePow (d:F)).scalePow (d:F)) :=
    eqAux (base.cpow (k+1))
  exact eq ▸ r

theorem root_table_covers_of_recurrence (d : Int) (dp : 0<d) (table : Nat→V) (base : Point F)
    (hz : Covers (table 0) (Point.one.scalePow (d:F)))
    (hb : Covers (table 1) (base.scalePow (d:F)))
    (n : Nat) (checks : (List.range n).all (rootNextCheck d table)=true) :
    ∀ k≤n,Covers (table k) ((base.cpow k).scalePow (d:F)) := by
  intro k
  induction k with
  | zero => intro _; exact hz
  | succ k ih =>
    intro h
    have ll : k<n := by omega
    exact rootNextCheck_sound d dp table base hb k (ih (by omega))
      (List.all_eq_true.mp checks _ (List.mem_range.mpr ll))

#print axioms root_table_covers_of_recurrence
end A359AllOrder
