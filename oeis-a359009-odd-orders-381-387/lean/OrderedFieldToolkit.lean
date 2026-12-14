import Lean

namespace AwgnFieldToolkit

-- Shared parameters are intentional: the toolkit is used with one scalar structure.
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem le_refl {a : F} : a≤a := Std.IsPreorder.le_refl a
theorem le_trans {a b c : F} (h : a≤b) (h' : b≤c) : a≤c :=
  Std.IsPreorder.le_trans a b c h h'
theorem le_antisymm {a b : F} (h : a≤b) (h' : b≤a) : a=b :=
  Std.IsPartialOrder.le_antisymm a b h h'
theorem le_of_lt {a b : F} (h : a<b) : a≤b :=
  ((Std.LawfulOrderLT.lt_iff a b).mp h).1
theorem le_total {a b : F} : a≤b ∨ b≤a := Std.IsLinearPreorder.le_total a b
theorem lt_of_le_ne {a b : F} (h : a≤b) (hne : a≠b) : a<b :=
  (Std.LawfulOrderLT.lt_iff a b).mpr ⟨h,fun h' => hne (le_antisymm h h')⟩
theorem mul_pos {a b : F} (ha : 0<a) (hb : 0<b) : 0<a*b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  rwa [Lean.Grind.Semiring.zero_mul] at h
theorem mul_nonneg {a b : F} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := by
  by_cases ea : 0=a
  · rw [←ea,Lean.Grind.Semiring.zero_mul]; exact le_refl
  by_cases eb : 0=b
  · rw [←eb,Lean.Grind.Semiring.mul_zero]; exact le_refl
  exact le_of_lt (mul_pos (lt_of_le_ne ha ea) (lt_of_le_ne hb eb))
theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a≤b) (hc : 0≤c) :
    a*c≤b*c := by
  by_cases e : a=b
  · rw [e]; exact le_refl
  by_cases ec : 0=c
  · rw [←ec,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.mul_zero]; exact le_refl
  exact le_of_lt (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (lt_of_le_ne h e) (lt_of_le_ne hc ec))
theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a≤b) (hc : 0≤c) :
    c*a≤c*b := by
  rw [Lean.Grind.CommSemiring.mul_comm c a, Lean.Grind.CommSemiring.mul_comm c b]
  exact mul_le_mul_of_nonneg_right h hc
theorem add_zero (a : F) : a+0=a := Lean.Grind.Semiring.add_zero a
theorem zero_add (a : F) : 0+a=a := by grind
theorem mul_add (a b c : F) : a*(b+c)=a*b+a*c := Lean.Grind.Semiring.left_distrib a b c
theorem mul_comm (a b : F) : a*b=b*a := Lean.Grind.CommSemiring.mul_comm a b
theorem mul_zero (a : F) : a*0=0 := Lean.Grind.Semiring.mul_zero a
theorem zero_mul (a : F) : 0*a=0 := Lean.Grind.Semiring.zero_mul a
theorem neg_mul (a b : F) : (-a)*b=-(a*b) := by grind
theorem div_mul_cancel {a b : F} (hb : b≠0) : a/b*b=a := by grind

end AwgnFieldToolkit

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
