import AWGNPositiveExp

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem positive_exp_geometric_cap (a : R) (ha : 0≤a) :
    (1-a)*positiveExp a ha≤1 := by
  have H (n : Nat) : (1-a)*expPartial a n+a*expTerm a n≤1 := by
    induction n with
    | zero =>
      change (1-a)*1+a*1≤1
      grind
    | succ n ih =>
      have T := exp_term_comparison a ha n a (by
        have J := AwgnFieldToolkit.mul_nonneg ha (nat_real_nonnegative n)
        grind)
      change (1-a)*(expPartial a n+expTerm a (n+1))+a*expTerm a (n+1)≤1
      grind
  have Hn n : (1-a)*expPartial a n≤1 := by
    have I := H n
    have J := AwgnFieldToolkit.mul_nonneg ha (exp_term_nonnegative a ha n)
    grind
  have HL := limit_mul (fun _=>1-a) (expPartial a) (1-a) (positiveExp a ha)
    (limit_const _) (positive_exp_converges a ha)
  exact limit_preserves_le _ _ _ _ HL (limit_const 1) ⟨0,fun n _=>Hn n⟩

noncomputable def realExp (x : R) : R := by
  classical
  exact if h : 0≤x then positiveExp x h else 1/positiveExp (-x) (by grind)

theorem real_exp_nonnegative (x : R) : 0≤realExp x := by
  unfold realExp
  split
  · have H := positive_exp_tangent x ‹0≤x›
    grind
  · have H := positive_exp_tangent (-x) (by grind)
    exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (by grind))

theorem real_exp_tangent (x : R) : 1+x≤realExp x := by
  unfold realExp
  split
  · exact positive_exp_tangent x ‹0≤x›
  · have Ha : 0≤-x := by grind
    have T := positive_exp_tangent (-x) Ha
    have hp : 0<positiveExp (-x) Ha := by grind
    by_cases H : -x<1
    · apply le_div_of_mul_le _ _ _ hp
      have J := positive_exp_geometric_cap (-x) Ha
      grind
    · have J := inverse_positive_of_positive _ hp
      grind

theorem all_unit_sequences_exponential_lower {m d k : Nat}
    (hm : m=d+k) (hk : 1<k) (hd : d≤k+3)
    (X : Nat→Fin m→Fin d→R)
    (hu : ∀ t i,AwgnFieldProjection.dot (X t i) (X t i)=1)
    (s : Nat→R) (hs : ∀ t,0<s t) (hinf : AwgnSphere.TendsPositiveInfinity s) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp (s t) (X t) :=
  all_unit_sequences_orthoplex_tangent_lower hm hk hd X hu s hs hinf
    realExp real_exp_nonnegative real_exp_tangent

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
