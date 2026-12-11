import AWGNMonotoneConvergence

namespace AwgnCompletion
local notation "R" => RatCompletion

noncomputable def expTerm (a : R) : Nat→R
  | 0 => 1
  | n+1 => expTerm a n*a/((n:R)+1)

noncomputable def expPartial (a : R) : Nat→R
  | 0 => 1
  | n+1 => expPartial a n+expTerm a (n+1)

theorem nat_real_nonnegative (n : Nat) : (0:R)≤(n:R) := by
  change ofRat 0 ≤ ofRat (n:Rat)
  apply (rat_le_iff 0 (n:Rat)).mpr
  exact_mod_cast Nat.zero_le n

theorem nat_real_le {m n : Nat} (h : m≤n) : (m:R)≤(n:R) := by
  change ofRat (m:Rat) ≤ ofRat (n:Rat)
  apply (rat_le_iff _ _).mpr
  exact_mod_cast h

theorem exp_term_nonnegative (a : R) (ha : 0≤a) (n : Nat) : 0≤expTerm a n := by
  induction n with
  | zero => simp [expTerm];grind
  | succ n ih =>
    unfold expTerm
    have H := nat_real_nonnegative n
    apply le_div_of_mul_le _ _ _ (by grind)
    have J := AwgnFieldToolkit.mul_nonneg ih ha
    grind

theorem exp_partial_monotone (a : R) (ha : 0≤a) (n m : Nat) (h : n≤m) :
    expPartial a n≤expPartial a m := by
  induction h with
  | refl => exact AwgnFieldToolkit.le_refl
  | @step m _ ih =>
    have H := exp_term_nonnegative a ha (m+1)
    change expPartial a n≤expPartial a m+expTerm a (m+1)
    grind

theorem exp_term_comparison (a : R) (ha : 0≤a) (n : Nat) (r : R)
    (h : a≤r*((n:R)+1)) : expTerm a (n+1)≤r*expTerm a n := by
  let p : R := (n:R)+1
  have hp : 0<p := by have H:=nat_real_nonnegative n;dsimp [p];grind
  have E : expTerm a (n+1)*p=expTerm a n*a := AwgnFieldToolkit.div_mul_cancel (by grind)
  have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left h (exp_term_nonnegative a ha n)
  by_cases H : expTerm a (n+1)≤r*expTerm a n
  · exact H
  · exfalso
    have T := AwgnFieldToolkit.mul_pos hp (show 0<expTerm a (n+1)-r*expTerm a n by grind)
    dsimp only [p] at E T
    grind

theorem exp_partial_bounded (a : R) (ha : 0≤a) : ∃ M:R,∀ n,expPartial a n≤M := by
  obtain ⟨N,hN⟩ := natural_strictly_above_real (2*a)
  let M := expPartial a N+expTerm a N
  have tail n (hn : N≤n) : expTerm a (n+1)≤(1/2)*expTerm a n := by
    have H := nat_real_le hn
    exact exp_term_comparison a ha n (1/2) (by grind)
  have H (q : Nat) : expPartial a (N+q)+expTerm a (N+q)≤M := by
    induction q with
    | zero => exact AwgnFieldToolkit.le_refl
    | succ q ih =>
      have J := tail (N+q) (by omega)
      change expPartial a (N+q)+expTerm a (N+q+1)+expTerm a (N+q+1)≤M
      grind
  refine ⟨M,fun n=>?_⟩
  by_cases hn : n≤N
  · have J := exp_partial_monotone a ha n N hn
    have P := exp_term_nonnegative a ha N
    dsimp [M]
    grind
  · have J := H (n-N)
    rw [Nat.add_sub_of_le (by omega : N≤n)] at J
    have P := exp_term_nonnegative a ha n
    grind

noncomputable def positiveExp (a : R) (ha : 0≤a) : R :=
  Classical.choose (by
    obtain ⟨M,hM⟩ := exp_partial_bounded a ha
    exact monotone_bounded_real_converges (expPartial a) M (exp_partial_monotone a ha) hM)

theorem positive_exp_converges (a : R) (ha : 0≤a) :
    RealConverges (expPartial a) (positiveExp a ha) :=
  Classical.choose_spec (by
    obtain ⟨M,hM⟩ := exp_partial_bounded a ha
    exact monotone_bounded_real_converges (expPartial a) M (exp_partial_monotone a ha) hM)

theorem positive_exp_tangent (a : R) (ha : 0≤a) : 1+a≤positiveExp a ha := by
  have T := limit_of_nondecreasing_ge_term (expPartial a) _ (positive_exp_converges a ha)
    (exp_partial_monotone a ha) 1
  change 1+1*a/((0:R)+1)≤positiveExp a ha at T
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
