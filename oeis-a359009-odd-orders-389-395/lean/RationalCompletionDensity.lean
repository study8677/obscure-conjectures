import RationalCompletionOrder
import RationalBisection

namespace AwgnCompletion

local notation "R" => RatCompletion

theorem rat_lt_iff (a b : Rat) : ofRat a < ofRat b ↔ a<b := by
  change Separated (fun _=>a) (fun _=>b) ↔ a<b
  constructor
  · intro H
    obtain ⟨d,hd,N,H⟩ := H
    have h := H N (Nat.le_refl _)
    grind
  · intro h
    exact ⟨b-a, by grind, 0, fun _ _=>by grind⟩

theorem rat_le_iff (a b : Rat) : ofRat a ≤ ofRat b ↔ a≤b := by
  change (ofRat a=ofRat b ∨ ofRat a < ofRat b) ↔ a≤b
  constructor
  · intro h
    rcases h with e|l
    · have h := rat_injective a b e
      grind
    · exact Rat.le_of_lt ((rat_lt_iff a b).mp l)
  · intro h
    by_cases e : a=b
    · exact Or.inl (congrArg ofRat e)
    · have H : a<b := by grind
      exact Or.inr ((rat_lt_iff a b).mpr H)

theorem rat_sub (a b : Rat) : ofRat (a-b) = ofRat a-ofRat b := by
  rw [Rat.sub_eq_add_neg,ofRat_add,ofRat_neg]
  rfl

theorem approx_in_gap (a : RatCauchySeq) (e : Rat) (he : 0<e) :
    ∃ N, ∀ n, N≤n →
      less (Quotient.mk cauchySetoid a) (ofRat (a.val n+e)) ∧
      less (ofRat (a.val n-e)) (Quotient.mk cauchySetoid a) := by
  have hh : 0<e/2 := by grind
  obtain ⟨N,H⟩ := a.property (e/2) hh
  refine ⟨N,?_⟩
  intro n hn
  constructor
  · change Separated a.val (fun _=>a.val n+e)
    refine ⟨e/2,hh,N,?_⟩
    intro j hj
    have K := H j n hj hn
    grind
  · change Separated (fun _=>a.val n-e) a.val
    refine ⟨e/2,hh,N,?_⟩
    intro j hj
    have K := H n j hn hj
    grind

theorem rational_approx (x : R) (e : Rat) (he : 0<e) :
    ∃ q : Rat, ofRat (q-e)<x ∧ x<ofRat (q+e) := by
  refine Quotient.inductionOn x ?_
  intro a
  obtain ⟨N,H⟩ := approx_in_gap a e he
  obtain ⟨H1,H2⟩ := H N (Nat.le_refl _)
  exact ⟨a.val N,H2,H1⟩

theorem rational_approx_bounds (x : R) (e : Rat) (he : 0<e) :
    ∃ q : Rat, x-ofRat q < ofRat e ∧ ofRat q-x < ofRat e := by
  obtain ⟨q,Ha,Hb⟩ := rational_approx x e he
  refine ⟨q,?_,?_⟩
  · rw [ofRat_add] at Hb
    grind
  · rw [rat_sub] at Ha
    grind

theorem embedded_positive_lower_bound (x : R) (h : 0<x) :
    ∃ q : Rat, 0<q ∧ ofRat q < x := by
  revert h
  refine Quotient.inductionOn x ?_
  intro a H
  change Separated (fun _=>0) a.val at H
  obtain ⟨δ,hδ,N,H⟩ := H
  have hh : 0<δ/2 := by grind
  refine ⟨δ/2,hh,?_⟩
  change Separated (fun _=>δ/2) a.val
  refine ⟨δ/2,hh,N,?_⟩
  intro i hi
  have h1 := H i hi
  grind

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
