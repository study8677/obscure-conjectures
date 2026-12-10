import AWGNOrthogonalProjection

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem scaled_pair_lower (t u v D C : R)
    (ht : 0<t) (hD : 0≤D) (hC : 0≤C)
    (hu : -D≤u) (hv : -D≤v) (htu : t*u≤C) (htv : t*v≤C) :
    -(C*D) ≤ t*u*v := by
  have hCD := AwgnFieldToolkit.mul_nonneg hC hD
  by_cases h₁ : 0≤u
  · by_cases h₂ : 0≤v
    · have h := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ht) h₁) h₂
      grind
    · have h3 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ht) h₁
      have h4 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hv h3
      have h5 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right htu hD
      grind
  · by_cases h₂ : 0≤v
    · have h3 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ht) h₂
      have h4 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hu h3
      have h5 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right htv hD
      grind
    · have h3 : 0≤-u := by grind
      have h4 : 0≤-v := by grind
      have h5 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ht) h3) h4
      grind

theorem projection_entry_lower (t u v c D C B C' : R)
    (ht : 0<t) (hD : 0≤D) (hC : 0≤C) (hB : 0≤B) (hC' : 0≤C')
    (hu : -D≤u ∧ u≤D) (hv : -D≤v ∧ v≤D)
    (htu : t*u≤C) (htv : t*v≤C) (hc : c≤B) (htc : -C'≤t*c) :
    -(B*(C*D)) - C'*(D*D) ≤ t*c*u*v := by
  have hCD := AwgnFieldToolkit.mul_nonneg hC hD
  have hDD := AwgnFieldToolkit.mul_nonneg hD hD
  have hBCC := AwgnFieldToolkit.mul_nonneg hB hCD
  have hCDD := AwgnFieldToolkit.mul_nonneg hC' hDD
  by_cases hn : 0≤c
  · have h0 := scaled_pair_lower t u v D C ht hD hC hu.1 hv.1 htu htv
    have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left h0 hn
    have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hc hCD
    grind
  · have h0 : 0≤ -(t*c) := by
      have h1 : 0≤-c := by grind
      have h2 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ht) h1
      grind
    have h1 : -(t*c)≤C' := by grind
    have h2 := (real_mul_cap u v D D hu hv).2
    have h3 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left h2 h0
    have h4 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right h1 hDD
    grind

-- Error absorption in the moving-hyperplane estimate (§5).
theorem absorb_half (p m a d η : R)
    (hp : 0≤p) (hη0 : 0≤η) (hη : η≤1/2)
    (hm : m≤d+p) (h : p≤a+η*m) : p≤2*a+2*η*d := by
  have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hm hη0
  have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hη hp
  grind

-- Same-sign products stay bounded when the relative error shrinks.
theorem nonnegative_product_bound (x y C δ η : R)
    (hx : 0≤x) (hη : η≤1/2)
    (hlo : x-η*x-δ≤y) (hhi : y≤C) : x≤2*(C+δ) := by
  have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hη hx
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
