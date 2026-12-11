import RationalCompletionScaffold

namespace AwgnCompletion

theorem reciprocal_separated_bound (a b δ ε : Rat) (hδ : 0<δ) (hε : 0<ε)
    (hs : (δ≤a ∧ δ≤b) ∨ (a≤-δ ∧ b≤-δ))
    (hd : b-a < ε*(δ*δ)) : a⁻¹-b⁻¹<ε := by
  have ha : a ≠ 0 := by grind
  have hb : b ≠ 0 := by grind
  have hδ₂ := Rat.mul_pos hδ hδ
  have hab : δ*δ≤a*b := by
    rcases hs with h | h
    · have h1 := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt hδ)
      have h2 := Rat.mul_le_mul_of_nonneg_right h.1 (by grind)
        (b:=a) (c:=b)
      grind
    · have ha' : δ≤ -a := by grind
      have hb' : δ≤ -b := by grind
      have h1 := Rat.mul_le_mul_of_nonneg_left hb' (Rat.le_of_lt hδ)
      have hpos : 0≤-b := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_right ha' hpos
      grind
  have habpos : 0<a*b := by grind
  have ha1 := Rat.inv_mul_cancel a ha
  have hb1 := Rat.inv_mul_cancel b hb
  have hI : (a⁻¹-b⁻¹)*(a*b)=b-a := by grind
  have hεcap := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt hε)
  by_cases hp : a⁻¹-b⁻¹<ε
  · exact hp
  have hle : ε≤a⁻¹-b⁻¹ := by grind
  have hc := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt habpos)
  rw [hI] at hc
  have bad := Rat.le_trans hεcap hc
  grind

theorem eventually_uniform_sign (x : Nat→Rat) (hx : CauchyRat x)
    (h : ¬CloseRat x (fun _ => 0)) :
    ∃ δ : Rat, 0<δ ∧ ∃ N : Nat,
      (∀ a, N≤a → δ≤x a) ∨ (∀ a, N≤a → x a≤ -δ) := by
  by_cases ha : Separated (fun _ => 0) x
  · obtain ⟨δ,hδ,N,H⟩ := ha
    refine ⟨δ,hδ,N,Or.inl ?_⟩
    intro a ha
    have hh := H a ha
    grind
  by_cases hb : Separated x (fun _ => 0)
  · obtain ⟨δ,hδ,N,H⟩ := hb
    refine ⟨δ,hδ,N,Or.inr ?_⟩
    intro a ha
    have hh := H a ha
    grind
  exact False.elim (h (close_of_not_sep x _ hx (cauchy_const 0) hb ha))

theorem cauchy_reciprocal (x : Nat→Rat) (hx : CauchyRat x)
    (h : ¬CloseRat x (fun _ => 0)) : CauchyRat (fun n => (x n)⁻¹) := by
  obtain ⟨δ,hδ,N,U⟩ := eventually_uniform_sign x hx h
  intro ε hε
  have hpos := Rat.mul_pos hε (Rat.mul_pos hδ hδ)
  obtain ⟨M,H⟩ := hx (ε*(δ*δ)) hpos
  refine ⟨max N M,?_⟩
  intro a b ha hb
  have haN := Nat.le_trans (Nat.le_max_left N M) ha
  have hbN := Nat.le_trans (Nat.le_max_left N M) hb
  have haM := Nat.le_trans (Nat.le_max_right N M) ha
  have hbM := Nat.le_trans (Nat.le_max_right N M) hb
  have hd := H b a hbM haM
  have hs : (δ≤x a ∧ δ≤x b) ∨ (x a≤ -δ ∧ x b≤ -δ) := by
    rcases U with hU | hU
    · exact Or.inl ⟨hU a haN,hU b hbN⟩
    · exact Or.inr ⟨hU a haN,hU b hbN⟩
  exact reciprocal_separated_bound (x a) (x b) δ ε hδ hε hs hd

theorem represented (x : RatCompletion) : ∃ a : RatCauchySeq, Quotient.mk cauchySetoid a=x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact ⟨a,rfl⟩

noncomputable def representation (x : RatCompletion) : RatCauchySeq :=
  Classical.choose (represented x)

theorem representation_eq (x : RatCompletion) : Quotient.mk cauchySetoid (representation x)=x :=
  Classical.choose_spec (represented x)

noncomputable def inverse (x : RatCompletion) : RatCompletion := by
  classical
  exact if h : x=ofRat 0 then ofRat 0 else
    Quotient.mk cauchySetoid
      ⟨fun n => ((representation x).val n)⁻¹,
        cauchy_reciprocal (representation x).val (representation x).property (by
          intro H
          have e : Quotient.mk cauchySetoid (representation x)=ofRat 0 := Quotient.sound H
          exact h ((representation_eq x).symm.trans e))⟩

theorem inverse_zero : inverse (ofRat 0)=ofRat 0 := by
  simp [inverse]

theorem mul_inverse_cancel (x : RatCompletion) (h : x≠ofRat 0) :
    mul x (inverse x)=ofRat 1 := by
  have H0 : ¬CloseRat (representation x).val (fun _=>0) := by
    intro H
    have e : Quotient.mk cauchySetoid (representation x) = ofRat 0 := Quotient.sound H
    exact h ((representation_eq x).symm.trans e)
  have he : inverse x = Quotient.mk cauchySetoid
    ⟨fun n => ((representation x).val n)⁻¹,cauchy_reciprocal _ (representation x).property H0⟩ := by
    simp [inverse,h] <;> rfl
  have hxout : Quotient.mk cauchySetoid (representation x) = x := representation_eq x
  have ht : mul (Quotient.mk cauchySetoid (representation x))
        (Quotient.mk cauchySetoid ⟨fun n => ((representation x).val n)⁻¹,
          cauchy_reciprocal _ (representation x).property H0⟩) = ofRat 1 := by
    apply Quotient.sound
    change CloseRat (fun n=>(representation x).val n*((representation x).val n)⁻¹) (fun _=>1)
    obtain ⟨δ,hδ,N,H⟩ := eventually_uniform_sign (representation x).val (representation x).property H0
    intro ε hε
    refine ⟨N,?_⟩
    intro n hn
    have hnon : (representation x).val n ≠ 0 := by
      rcases H with H | H
      · have H' := H n hn; grind
      · have H' := H n hn; grind
    change (representation x).val n * ((representation x).val n)⁻¹ - 1 < ε ∧
      1 - (representation x).val n * ((representation x).val n)⁻¹ < ε
    rw [Rat.mul_inv_cancel _ hnon]
    grind
  rw [he]
  exact (congrArg (fun y => mul y (Quotient.mk cauchySetoid
    ⟨fun n => ((representation x).val n)⁻¹,
       cauchy_reciprocal _ (representation x).property H0⟩)) hxout.symm).trans ht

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
      n := n + 1
  logInfo m!"audited {n} local declarations"
