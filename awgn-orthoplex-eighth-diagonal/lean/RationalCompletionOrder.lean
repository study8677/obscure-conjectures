import RationalCompletionField

namespace AwgnCompletion

local notation "R" => RatCompletion

instance : LT R := ⟨less⟩
instance : LE R := ⟨fun a b => a=b ∨ a<b⟩

theorem lt_irrefl (x : R) : ¬x<x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact sep_irrefl a.val

theorem lt_trans {x y z : R} : x<y → y<z → x<z := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact sep_trans a.val b.val c.val

theorem lt_not_reverse {x y : R} (h : x<y) : ¬y<x :=
  fun h' => lt_irrefl x (lt_trans h h')

instance : Std.IsLinearOrder R where
  le_refl x := Or.inl rfl
  le_trans x y z a b := by
    rcases a with ha | ha
    · subst y; exact b
    · rcases b with hb | hb
      · subst z; exact Or.inr ha
      · exact Or.inr (lt_trans ha hb)
  le_antisymm x y a b := by
    rcases a with ha | ha
    · exact ha
    · rcases b with hb | hb
      · exact hb.symm
      · exact False.elim (lt_not_reverse ha hb)
  le_total x y := by
    rcases less_trichotomy x y with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)

instance : Std.LawfulOrderLT R where
  lt_iff x y := by
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      intro b
      rcases b with e | h'
      · subst y; exact lt_irrefl _ h
      · exact lt_not_reverse h h'
    · intro ⟨h,e⟩
      rcases h with he | hlt
      · exact False.elim (e (Or.inl he.symm))
      · exact hlt

theorem sep_add_right_iff (x y z : Nat→Rat) :
    Separated x y ↔ Separated (fun n => x n+z n) (fun n => y n+z n) := by
  constructor <;> intro H <;> obtain ⟨δ,hd,N,H⟩ := H <;> refine ⟨δ,hd,N,?_⟩
  · intro n hn
    have hh := H n hn
    grind
  · intro n hn
    have hh := H n hn
    grind

theorem lt_add_right_iff (a b c : R) : a<b ↔ a+c<b+c := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  exact sep_add_right_iff a.val b.val c.val

theorem eq_add_right_iff (a b c : R) : a=b ↔ a+c=b+c := by
  constructor
  · intro h; rw [h]
  · intro h
    rcases less_trichotomy a b with ht | he | ht
    · have H := (lt_add_right_iff a b c).mp ht
      rw [h] at H
      exact False.elim (lt_irrefl _ H)
    · exact he
    · have H := (lt_add_right_iff b a c).mp ht
      rw [h] at H
      exact False.elim (lt_irrefl _ H)

theorem sep_mul_positive (x y z : Nat→Rat) (h : Separated x y) (hz : Separated (fun _ => 0) z) :
    Separated (fun n=>x n*z n) (fun n=>y n*z n) := by
  obtain ⟨δ,hδ,N,H⟩ := h
  obtain ⟨η,hη,M,J⟩ := hz
  refine ⟨δ*η,Rat.mul_pos hδ hη,max N M,?_⟩
  intro n hn
  have hi := H n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hj := J n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hzη : η≤z n := by grind
  have hz0 : 0≤z n := by grind
  have H1 := Rat.mul_le_mul_of_nonneg_right hi hz0
  have H2 := Rat.mul_le_mul_of_nonneg_left hzη (Rat.le_of_lt hδ)
  change x n*z n+δ*η≤y n*z n
  grind

theorem lt_mul_positive_right {a b c : R} : a<b → 0<c → a*c<b*c := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  exact sep_mul_positive a.val b.val c.val

instance : Lean.Grind.OrderedRing R where
  add_le_left_iff c := or_congr (eq_add_right_iff _ _ c) (lt_add_right_iff _ _ c)
  zero_lt_one := by
    change Separated (fun _=>0) (fun _=>1)
    exact ⟨1, by decide, 0, fun _ _ => by simp <;> grind⟩
  mul_lt_mul_of_pos_right := lt_mul_positive_right
  mul_lt_mul_of_pos_left := by
    intro a b c hab hc
    have h := lt_mul_positive_right hab hc
    rw [Lean.Grind.CommSemiring.mul_comm c a, Lean.Grind.CommSemiring.mul_comm c b]
    exact h

end AwgnCompletion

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
