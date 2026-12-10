import AWGNSecondPhysicalRowBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_pos mul_nonneg)

theorem second_normalized_union_transfer {n a d : Nat}
    (E : Fin n→Fin d→R) (hi : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (γ : Fin a→R) (ρ : Fin n→Fin a)
    (Z : Fin d→R) (u : Fin n→R) (t s M η G S K : R)
    (t0 : 0<t) (sp : 0<s) (M0 : 0≤M) (G0 : 0≤G) (S0 : 0≤S)
    (γ0 : ∀ i,0<γ i) (γ1 : finSum γ=1)
    (u_eq : ∀ i,u i=t*γ (ρ i)) (Z_eq : ∀ j,Z j=t*coordinates X γ j)
    (rhs : ∀ i,s*realAbs (dot (E i) Z)≤M*u i)
    (ηH : η≤1/2)
    (diag : ∀ i,finSum (fun j=>realAbs (axisDefect E i j)*u j)≤η*u i) :
    let U := coordinates X γ
    let P := orthogonalResidual E hi U
    (∀ Y : Fin d→R,
      (∀ i,dot (X i) Y≤K) →
      (∀ i,realAbs (dot (E i) Y)≤(S*s)*(K-dot (X (ρ i)) Y)) →
      realAbs (dot U Y-dot P Y)≤(2*M*S*(n:R))*(K-dot U Y)) ∧
    (∀ Y B : Fin d→R,
      (∀ i,dot (X i) Y≤K) →
      (∀ i,realAbs (dot B (X i))≤(S*s)*(K-dot (X i) Y)) →
      (∀ i,realAbs (dot B (E i))≤(G*(s*s))*(K-dot (X (ρ i)) Y)) →
      realAbs (dot B P)≤(s*(S+2*M*G*(n:R)))*(K-dot U Y)) := by
  intro U P
  have s0 := AwgnFieldToolkit.le_of_lt sp
  let L := M/s
  have Ls : L*s=M := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have L0 : 0≤L := by
    by_cases E : 0≤L
    · exact E
    · have T := mul_pos (show 0< -L by grind only) sp
      grind only
  have diag' i : finSum (fun j=>realAbs (axisDefect E i j)*γ (ρ j))≤η*γ (ρ i) := by
    apply positive_scale_le_cancel t0
    have E' : (fun j=>realAbs (axisDefect E i j)*u j)=
        (fun j=>t*(realAbs (axisDefect E i j)*γ (ρ j))) := by
      funext j
      rw [u_eq]
      grind only
    have H := diag i
    rw [E',finSum_scale,u_eq] at H
    grind only
  have rhs' i : realAbs (dot (E i) U)≤L*γ (ρ i) := by
    have H := rhs i
    have EE : Z=(fun j=>t*U j) := funext Z_eq
    rw [EE,dot_scale_right_real,site_abs_mul_nonnegative _ _ (AwgnFieldToolkit.le_of_lt t0),u_eq] at H
    apply positive_scale_le_cancel (mul_pos t0 sp)
    grind only
  constructor
  · intro Y upper sharp
    have E := second_balance_projection_relative_of_row_budgets E hi X Y ρ γ K (S*s) L η
      (mul_nonneg S0 s0) L0 ηH γ0 γ1 sharp upper rhs' diag'
    have eq : 2*L*(S*s)*(n:R)=2*M*S*(n:R) := by
      calc
        _=2*(L*s)*S*(n:R) := by grind only
        _=_ := by rw [Ls]
    dsimp only at E
    rwa [eq] at E
  · intro Y B upper sharp gsharp
    have E := second_balance_projection_external_axis_of_row_budgets E hi X Y B ρ γ K (S*s) (G*(s*s)) L η
      (mul_nonneg S0 s0) (mul_nonneg G0 (mul_nonneg s0 s0)) L0 ηH γ0 γ1 sharp gsharp upper rhs' diag'
    have eq : S*s+2*L*(G*(s*s))*(n:R)=s*(S+2*M*G*(n:R)) := by
      calc
        _=s*(S+2*(L*s)*G*(n:R)) := by grind only
        _=_ := by rw [Ls]
    dsimp only at E
    rwa [eq] at E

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
