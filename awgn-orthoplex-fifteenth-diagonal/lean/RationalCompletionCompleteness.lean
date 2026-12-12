import RationalCompletionDensity

namespace AwgnCompletion

local notation "R" => RatCompletion

open AwgnBisection (dyadicWidth dyadic_eventually_small)

theorem dyadic_positive (n : Nat) : 0 < dyadicWidth 1 n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [dyadicWidth]; grind

theorem dyadic_mono {m n : Nat} (h : m≤n) :
    dyadicWidth 1 n ≤ dyadicWidth 1 m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step q _ ih =>
    simp only [dyadicWidth]
    have hp := dyadic_positive q
    grind

theorem dyadic_tail (ε : Rat) (he : 0<ε) :
    ∃ N, ∀ n, N≤n → dyadicWidth 1 n < ε := by
  obtain ⟨N,H⟩ := dyadic_eventually_small 1 ε he
  refine ⟨N,?_⟩
  intro n hn
  have h := dyadic_mono hn
  grind

def RealCauchy (x : Nat → R) : Prop :=
  ∀ ε : R, 0<ε → ∃ N : Nat, ∀ a b, N≤a → N≤b → x a-x b<ε

def RealConverges (x : Nat → R) (y : R) : Prop :=
  ∀ ε : R, 0<ε → ∃ N : Nat, ∀ n, N≤n → x n-y<ε ∧ y-x n<ε

noncomputable def rationalApproxSeq (x : Nat → R) (n : Nat) : Rat :=
  Classical.choose (rational_approx_bounds (x n) (dyadicWidth 1 n) (dyadic_positive n))

theorem rationalApproxSeq_bounds (x : Nat→R) (n : Nat) :
    x n-ofRat (rationalApproxSeq x n) < ofRat (dyadicWidth 1 n) ∧
      ofRat (rationalApproxSeq x n)-x n < ofRat (dyadicWidth 1 n) :=
  Classical.choose_spec (rational_approx_bounds (x n) (dyadicWidth 1 n) (dyadic_positive n))

theorem rationalApproxSeq_cauchy (x : Nat→R) (hx : RealCauchy x) :
    CauchyRat (rationalApproxSeq x) := by
  intro ε he
  have hd : 0<ε/3 := by grind
  have hp : (0 : R)<ofRat (ε/3) := (rat_lt_iff 0 _).mpr hd
  obtain ⟨N,H⟩ := hx _ hp
  obtain ⟨M,J⟩ := dyadic_tail (ε/3) hd
  refine ⟨max N M,?_⟩
  intro a b ha hb
  have hNa := Nat.le_trans (Nat.le_max_left _ _) ha
  have hNb := Nat.le_trans (Nat.le_max_left _ _) hb
  have hMa := Nat.le_trans (Nat.le_max_right _ _) ha
  have hMb := Nat.le_trans (Nat.le_max_right _ _) hb
  have qa := rationalApproxSeq_bounds x a
  have qb := rationalApproxSeq_bounds x b
  have da := (rat_lt_iff _ _).mpr (J a hMa)
  have db := (rat_lt_iff _ _).mpr (J b hMb)
  have Hab := H a b hNa hNb
  apply (rat_lt_iff (rationalApproxSeq x a-rationalApproxSeq x b) ε).mp
  rw [rat_sub]
  have heq : ofRat (ε/3)+ofRat (ε/3)+ofRat (ε/3)=ofRat ε := by
    rw [←ofRat_add, ←ofRat_add]
    congr 1
    grind
  rw [← heq]
  grind

theorem limit_of_rational_representative (s : RatCauchySeq) :
    RealConverges (fun n => ofRat (s.val n)) (Quotient.mk cauchySetoid s) := by
  intro ε he
  obtain ⟨e,hp,he0⟩ := embedded_positive_lower_bound ε he
  obtain ⟨N,H⟩ := approx_in_gap s e hp
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨H1,H2⟩ := H n hn
  rw [ofRat_add] at H1
  rw [rat_sub] at H2
  let z : R := Quotient.mk cauchySetoid s
  change z < ofRat (s.val n)+ofRat e at H1
  change ofRat (s.val n)-ofRat e < z at H2
  change ofRat (s.val n) - z < ε ∧ z - ofRat (s.val n) < ε
  grind

theorem limits_by_approximation (x : Nat → R) (r : Nat → Rat)
    (h : CauchyRat r)
    (near : ∀ ε : R, 0 < ε → ∃ N, ∀ n, N≤n →
      x n-ofRat (r n)<ε ∧ ofRat (r n)-x n<ε) :
    RealConverges x (Quotient.mk cauchySetoid ⟨r,h⟩) := by
  let s : RatCauchySeq := ⟨r,h⟩
  let y : R := Quotient.mk cauchySetoid s
  have C := limit_of_rational_representative s
  intro ε he
  have hhalf : 0 < ε/2 := by grind
  obtain ⟨N,H⟩ := C (ε/2) hhalf
  obtain ⟨M,J⟩ := near (ε/2) hhalf
  refine ⟨max N M,?_⟩
  intro n hn
  have hN := H n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hM := J n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change ofRat (r n)-y<ε/2 ∧ y-ofRat (r n)<ε/2 at hN
  change x n-y<ε ∧ y-x n<ε
  grind

theorem cauchy_complete (x : Nat→R) (hx : RealCauchy x) : ∃ y : R, RealConverges x y := by
  have h := rationalApproxSeq_cauchy x hx
  refine ⟨Quotient.mk cauchySetoid ⟨rationalApproxSeq x,h⟩,limits_by_approximation x _ h ?_⟩
  intro ε he
  obtain ⟨e,hp,he0⟩ := embedded_positive_lower_bound ε he
  obtain ⟨N,H⟩ := dyadic_tail e hp
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨g1,g2⟩ := rationalApproxSeq_bounds x n
  have d := (rat_lt_iff _ _).mpr (H n hn)
  exact ⟨lt_trans g1 (lt_trans d he0), lt_trans g2 (lt_trans d he0)⟩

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
