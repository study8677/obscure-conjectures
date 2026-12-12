import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem boundary_three_support_routes {d : Nat} (x y z : Fin d→R)
    (Ω Ξ g a b : R) (g0 : 0≤g) (a0 : 0≤a) (b0 : 0≤b) (active : 0<a∨0<b)
    (az : 0<a→Ω=0) (bz : 0<b→Ξ=0)
    (xn : Ω=0→∃ j,x j≠0) (yn : Ξ=0→∃ j,y j≠0)
    (boundary : g=0∨a=0∨b=0)
    (rel : ∀ j,g*z j+a*x j+b*y j=0) :
    (Ω=0 ∧ Ξ=0 ∧ ∃ r:R,0<r ∧ ∀ j,x j+r*y j=0) ∨
    (Ω=0 ∧ ∃ r:R,0<r ∧ ∀ j,x j+r*z j=0) ∨
    (Ξ=0 ∧ ∃ r:R,0<r ∧ ∀ j,y j+r*z j=0) := by
  have nonone (ap : 0<a) (gz : g=0) (bZ : b=0) : False := by
    obtain ⟨j,jn⟩ := xn (az ap)
    have H := rel j
    rw [gz,bZ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,
      AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero] at H
    grind only
  have nontwo (bp : 0<b) (gz : g=0) (aZ : a=0) : False := by
    obtain ⟨j,jn⟩ := yn (bz bp)
    have H := rel j
    rw [gz,aZ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,
      AwgnFieldToolkit.zero_add,AwgnFieldToolkit.zero_add] at H
    grind only
  have norm (a b x y : R) (ap : 0<a) (H : a*x+b*y=0) : x+(b/a)*y=0 := by
    have G : a*x+b*y+(0:R)*x+(0:R)*x=0 := by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using H
    have Z := awgn_normalize_quad _ _ _ _ _ _ _ _ ap G
    rwa [awgn_div_zero_num _ ap,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at Z
  rcases boundary with gz|aZ|bZ
  · have ap : 0<a := by
      by_cases h : 0<a
      · exact h
      · have ae : a=0 := by grind only
        rcases active with ap|bp
        · exact False.elim (h ap)
        · exact False.elim (nontwo bp gz ae)
    have bp : 0<b := by
      by_cases h : 0<b
      · exact h
      · have be : b=0 := by grind only
        exact False.elim (nonone ap gz be)
    refine Or.inl ⟨az ap,bz bp,b/a,(dual_positive_quantities_nonzero _ _ bp ap).2.2.2,?_⟩
    intro j
    apply norm _ _ _ _ ap
    have H := rel j
    rwa [gz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
  · have bp : 0<b := by
      rcases active with ap|bp
      · grind only
      · exact bp
    have gp : 0<g := by
      by_cases gp : 0<g
      · exact gp
      · have gz : g=0 := by grind only
        exact False.elim (nontwo bp gz aZ)
    refine Or.inr (Or.inr ⟨bz bp,g/b,(dual_positive_quantities_nonzero _ _ gp bp).2.2.2,?_⟩)
    intro j
    apply norm _ _ _ _ bp
    have H := rel j
    rw [aZ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
    grind only
  · have ap : 0<a := by
      rcases active with ap|bp
      · exact ap
      · grind only
    have gp : 0<g := by
      by_cases gp : 0<g
      · exact gp
      · have gz : g=0 := by grind only
        exact False.elim (nonone ap gz bZ)
    refine Or.inr (Or.inl ⟨az ap,g/a,(dual_positive_quantities_nonzero _ _ gp ap).2.2.2,?_⟩)
    intro j
    apply norm _ _ _ _ ap
    have H := rel j
    rw [bZ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
    grind only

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
