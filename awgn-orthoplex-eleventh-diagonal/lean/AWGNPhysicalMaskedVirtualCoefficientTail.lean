import AWGNMaskedVirtualOwnerReceiver
import AWGNScaledRowProjectionCoefficientTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2300000 in
/-- First-scale coefficient envelope for a masked physical source. -/
theorem physical_masked_virtual_coefficient_tail {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) 
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (live : Fin a→Bool) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : VirtualOwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M C : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (C0 : 0≤C)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤C*s t*D t (g u) (g i)) :
    let U := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    let ρ := fun t i=>match o i with | some j=>θ t j/s t | none=>1
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hw (t+J)) (U (t+J)) i)≤e t*ρ (t+J) i := by
  intro U ρ
  let Z' := fun t=>maskOwnerSource live (Z t)
  have Z0 (x : Fin d→R) : realAbs (dot x (fun _=>0))=0 := by
    rw [AwgnFieldProjection.dot_zero_right]
    unfold realAbs;split <;> grind only
  have f0 t i j : realAbs (dot (W t j) (Z' t i))≤Q*s t*Nw t j*N t i := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0]
      exact mul_nonneg (mul_nonneg (mul_nonneg Q0 (le_of_lt (S.sp t))) (Nw0 t j)) (S.n0 t i)
    · simpa only [Z',maskOwnerSource,E,ite_true] using force t i j
  have fs t i j u (hj : o j=some u) (ne : g u≠g i) :
      realAbs (dot (W t j) (Z' t i))*(α t u*α t i)≤C*s t*D t (g u) (g i) := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0,
        AwgnFieldToolkit.zero_mul]
      exact mul_nonneg (mul_nonneg C0 (le_of_lt (S.sp t))) (S.g0 t u i ne)
    · simpa only [Z',maskOwnerSource,E,ite_true] using forceSharp t i j u hj ne
  have ρp t i : 0<ρ t i := by
    cases H:o i with
    | none => simp only [ρ,H];grind only
    | some j => simpa only [ρ,H] using (dual_positive_quantities_nonzero _ _ (S.tp t j) (S.sp t)).2.2.2
  exact scaled_row_projection_coefficient_tail W hw U ρ ρp
    (physical_virtual_owner_gram_vanish W o g s α θ N w lam L P D S Nw H G M H0 G0 M0 Nw0 owned free coarse sharp)
    (weighted_raw_forcing_from_entry_limits W Z' θ ρ (fun t i=>le_of_lt (S.tp t i)) ρp
      (physical_virtual_owner_forcing_vanish W Z' o g s α θ N w lam L P D S Nw Q C M Q0 C0 Nw0 owned free f0 fs))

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
