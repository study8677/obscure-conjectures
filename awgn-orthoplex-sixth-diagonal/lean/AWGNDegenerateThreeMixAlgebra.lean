import AWGNCrossReceiverLimits

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem relative_deficit_upper (K U V a b : R) (hU : U≤K) (ha : a≤1/2)
    (h : realAbs (U-V)≤a*(K-U)+b) :
    K-U≤2*(K-V+b) := by
  have H := (realAbs_bounds (U-V)).2.1
  have J := AwgnFieldToolkit.mul_nonneg (show 0≤1/2-a by grind) (show 0≤K-U by grind)
  grind

theorem cancellation_convex_pair (ell : R) (hl : 0≤ell) :
    let θ := 1/(1+ell)
    let γ := ell/(1+ell)
    0<θ ∧ θ≤1 ∧ 0≤γ ∧ θ+γ=1 ∧ γ=θ*ell := by
  intro θ γ
  have D : 0<1+ell := by grind
  have Dn : 1+ell≠0 := by grind
  have hp : 0<θ := inverse_positive_of_positive _ D
  have F : θ*(1+ell)=1 := AwgnFieldToolkit.div_mul_cancel Dn
  have G : γ*(1+ell)=ell := AwgnFieldToolkit.div_mul_cancel Dn
  have E : γ=θ*ell := by
    have P : (γ-θ*ell)*(1+ell)=0 := by grind
    grind
  have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hp) hl
  exact ⟨hp,by grind,by grind,by grind,E⟩

theorem weighted_negative_projected_deficit (K U ell B a b : R)
    (hK : 0≤K+b) (hU : U≤K) (ha : a≤1/2) (hl : 0≤ell)
    (h : realAbs (U-(-ell*B))≤a*(K-U)+b) :
    let θ := 1/(1+ell)
    let γ := ell/(1+ell)
    θ*(K-U)≤2*(K+b)+2*γ*B := by
  intro θ γ
  obtain ⟨ht,ht1,_,_,hγ⟩ := cancellation_convex_pair ell hl
  change 0<θ at ht
  change θ≤1 at ht1
  change γ=θ*ell at hγ
  have E := relative_deficit_upper K U (-ell*B) a b hU ha h
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E (AwgnFieldToolkit.le_of_lt ht)
  have G := AwgnFieldToolkit.mul_nonneg (show 0≤1-θ by grind) hK
  grind

theorem cancellation_weighted_singleton (ell : R) (hl : 0≤ell)
    {d : Nat} (A B : Fin d→R) (h : ∀ j,A j= -ell*B j) :
    let θ := 1/(1+ell)
    let γ := ell/(1+ell)
    ∀ j,θ*A j+γ*B j=0 := by
  intro θ γ j
  have E := (cancellation_convex_pair ell hl).2.2.2.2
  change γ=θ*ell at E
  rw [h j,E]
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
