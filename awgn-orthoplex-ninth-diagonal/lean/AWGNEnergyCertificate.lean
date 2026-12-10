import AWGNLimitCode

namespace AwgnSphere

open AwgnCompletion
local notation "R" => RatCompletion

-- Nonnegative e_j satisfying the tangent inequality, regardless of how computed.
structure Term where
  weight : R
  score : R
  value : R

def weights (l : List Term) : R := (l.map Term.weight).foldr (· + ·) 0
def values (l : List Term) : R := (l.map Term.value).foldr (· + ·) 0
def scoreMass (l : List Term) : R := (l.map fun a => a.weight * a.score).foldr (· + ·) 0

theorem weighted_tangent_pre (l : List Term) (cap : R)
    (h : ∀ a ∈ l, 0 ≤ a.weight ∧ a.weight ≤ cap ∧ 0 ≤ a.value ∧ 1+a.score ≤ a.value) :
    weights l + scoreMass l ≤ cap * values l := by
  induction l with
  | nil => simp [weights, scoreMass, values] <;> grind
  | cons a l ih =>
    have ha := h a (by simp)
    have hs := ih (by
      intro v hv
      exact h v (by simp [hv]))
    have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left ha.2.2.2 ha.1
    have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha.2.1 ha.2.2.1
    simp only [weights, scoreMass, values, List.map_cons, List.foldr_cons] at *
    grind

theorem weighted_tangent (l : List Term) (cap : R)
    (h : ∀ a ∈ l, 0 ≤ a.weight ∧ a.weight ≤ cap ∧ 0 ≤ a.value ∧ 1+a.score ≤ a.value)
    (hw : weights l=1) : 1 + scoreMass l ≤ cap * values l := by
  rw [← hw]
  exact weighted_tangent_pre l cap h

theorem finite_energy_certificate (l : List Term) (cap E K δ : R)
    (hK : 0<K) (hE : 0≤E)
    (hc0 : 0≤cap) (hc : cap*K≤1+δ)
    (ht : ∀ a ∈ l, 0≤a.weight ∧ a.weight≤cap ∧ 0≤a.value ∧ 1+a.score≤a.value)
    (hw : weights l=1) (hs : -δ≤scoreMass l)
    (he : values l≤E) :
    K*(1-δ)≤(1+δ)*E := by
  have H := weighted_tangent l cap ht hw
  have hE1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left he hc0
  have hg : 1-δ≤cap*E := by grind
  have hgK := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hg (AwgnFieldToolkit.le_of_lt hK)
  have hcE := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hc hE
  grind

theorem eventual_energy_certificate (E : Nat → R) (K : R) (hK : 0<K)
    (hE : ∀ n, 0≤E n)
    (h : ∀ δ:R, 0<δ → ∃ N, ∀ n, N≤n → ∃ (l : List Term) (cap : R),
      0≤cap ∧ cap*K≤1+δ ∧
      (∀ a ∈ l, 0≤a.weight ∧ a.weight≤cap ∧ 0≤a.value ∧ 1+a.score≤a.value) ∧
      weights l=1 ∧ -δ≤scoreMass l ∧ values l≤E n) :
    ∀ η:R, 0<η → ∃ N, ∀ n, N≤n → K-η≤E n := by
  intro η hη
  let δ := η/(4*K)
  have hden : 0<4*K := by grind
  have hdenne : 4*K≠0 := by grind
  have heq : δ*(4*K)=η := AwgnFieldToolkit.div_mul_cancel hdenne
  have hd : 0<δ := by
    by_cases h : 0<δ
    · exact h
    have hn : δ≤0 := by grind
    have h0 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hn
      (AwgnFieldToolkit.le_of_lt hden)
    rw [heq,AwgnFieldToolkit.zero_mul] at h0
    grind
  obtain ⟨N,H⟩ := h δ hd
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨l,cap,hc0,hc,ht,hw,hs,he⟩ := H n hn
  have H0 := finite_energy_certificate l cap (E n) K δ hK
    (hE n) hc0 hc ht hw hs he
  by_cases goal : K-η≤E n
  · exact goal
  have hg : E n<K-η := by grind
  have hp : 0<1+δ := by grind
  have HH := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hg hp
  have hnonneg := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hd)
    (AwgnFieldToolkit.le_of_lt hη)
  grind

end AwgnSphere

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
