import AWGNMergeProjectionBudget
import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (div_mul_cancel mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt le_trans)

theorem crossed_forcing_one_marginal (b s k l a D g : R)
    (h : 0<a) (s0 : 0≤s) (k0 : 0≤k) (l0 : 0≤l)
    (cap : realAbs b≤k*l*s*g) (marginal : a*g≤D) :
    realAbs b≤k*((l*s*D)/a) := by
  have m := mul_le_mul_of_nonneg_left marginal (mul_nonneg (mul_nonneg k0 l0) s0)
  have B := mul_le_mul_of_nonneg_right cap (le_of_lt h)
  have Rr := div_mul_cancel (a:=l*s*D) (show a≠0 by grind only)
  have H : (realAbs b)*a≤(k*((l*s*D)/a))*a := by
    calc
      _≤k*l*s*g*a := B
      _=k*l*s*(a*g) := by grind only
      _≤k*l*s*D := m
      _=_ := by grind only
  apply positive_scale_le_cancel h
  grind only

theorem merged_crossed_owned_forcing {p q a b d : Nat}
    (A : Fin p→Fin d→R) (B : Fin q→Fin d→R)
    (W : Fin (a+b)→Fin d→R) (P Q : Fin d→R)
    (oa : Fin a→Fin p) (ob : Fin b→Fin q)
    (α : Fin p→R) (β : Fin q→R) (K k lam mu s : R)
    (αp : ∀ i,0<α i) (βp : ∀ j,0<β j)
    (α1 : finSum α=1) (β1 : finSum β=1)
    (k0 : 0≤k) (s0 : 0≤s) (l0 : 0≤lam) (m0 : 0≤mu)
    (cap : ∀ i j,dot (A i) (B j)≤K)
    (R_A : ∀ i,dot P (W (Fin.castAdd b i))=0)
    (R_B : ∀ j,dot Q (W (Fin.natAdd a j))=0)
    (D_A : ∀ i,realAbs (dot Q (W (Fin.castAdd b i)))≤
      k*mu*s*(K-dot (A (oa i)) (coordinates B β)))
    (D_B : ∀ j,realAbs (dot P (W (Fin.natAdd a j)))≤
      k*lam*s*(K-dot (B (ob j)) (coordinates A α))) :
    let D := K-dot (coordinates A α) (coordinates B β)
    let Pre := fun j=>P j+Q j
    (∀ i,realAbs (dot Pre (W (Fin.castAdd b i)))≤k*((mu*s*D)/α (oa i))) ∧
    (∀ j,realAbs (dot Pre (W (Fin.natAdd a j)))≤k*((lam*s*D)/β (ob j))) := by
  intro D Pre
  have za i := le_of_lt (αp i)
  have zb i := le_of_lt (βp i)
  refine ⟨fun i=>?_,fun j=>?_⟩
  · unfold Pre
    rw [dot_add_left_real,R_A,AwgnFieldToolkit.zero_add]
    exact crossed_forcing_one_marginal _ s k mu (α (oa i)) D _ (αp _) s0 k0 m0 (D_A i)
      (dual_cross_marginal_budget A B α β K za zb α1 β1 cap (oa i))
  · unfold Pre
    rw [dot_add_left_real,R_B,AwgnFieldToolkit.add_zero]
    have H := dual_cross_marginal_budget B A β α K zb za β1 α1
      (fun i j=>by rw [dot_comm]; exact cap j i) (ob j)
    rw [dot_comm (coordinates B β)] at H
    exact crossed_forcing_one_marginal _ s k lam (β (ob j)) D _ (βp _) s0 k0 l0 (D_B j) H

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
