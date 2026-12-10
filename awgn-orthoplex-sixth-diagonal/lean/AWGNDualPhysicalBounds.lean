import AWGNDualScaledExteriorCharge
import AWGNGeneralPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem dual_global_positive_bound_of_convergence (x : Nat→R) (a : R) (h : RealConverges x a) :
    ∃ B : R,0<B ∧ ∀ t,realAbs (x t)≤B := by
  have initial (N : Nat) : ∃ M:R,0<M∧∀ t,t<N→realAbs (x t)≤M := by
    induction N with
    | zero => exact ⟨1,by grind only,fun _ h=>False.elim (by omega)⟩
    | succ N ih =>
      obtain ⟨M,mp,h⟩ := ih
      have a := (realAbs_bounds (x N)).1
      refine ⟨M+realAbs (x N),by grind only,fun t ht=>?_⟩
      by_cases e : t=N
      · rw [e];grind only
      · have U := h t (by omega);grind only
  obtain ⟨J,Y⟩ := h 1 (by grind only)
  obtain ⟨M,mp,hM⟩ := initial J
  have a0 := (realAbs_bounds a).1
  refine ⟨M+realAbs a+1,by grind only,fun t=>?_⟩
  by_cases tj : t<J
  · have H := hM t tj
    grind only
  · have H := Y t (by omega)
    have B := realAbs_bounds a
    unfold realAbs
    split <;> grind only

theorem dual_convex_profile_bounds {a : Nat}
    (α N : Nat→Fin a→R) (s : Nat→R) (h : ∀ t i,1≤N t i)
    (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (s0 : ∀ t,0≤s t) (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    let P := fun t=>finSum (fun i=>α t i*N t i)
    (∀ t,1≤P t) ∧ (∀ t i,α t i≤1) ∧
    (∀ t i,α t i*N t i≤P t) ∧ RealConverges (fun t=>s t*P t) 0 := by
  intro P
  have ess t i : 0≤α t i*N t i := mul_nonneg (α0 t i) (by have J:=h t i;grind only)
  have ap t i : α t i≤1 := by
    have J := finite_sum_entry_le (α t) (α0 t) i
    rwa [α1] at J
  refine ⟨fun t=>?_,ap,fun t i=>finite_sum_entry_le _ (ess t) i,?_⟩
  · have J := AwgnFieldProjection.finSum_le (α t) (fun i=>α t i*N t i) (fun i=>by
      have H := mul_le_mul_of_nonneg_left (h t i) (α0 t i)
      grind only)
    rwa [α1] at J
  · let E := fun t=>finSum (fun i=>s t*N t i)
    have E0 : RealConverges E 0 := by
      have J := limit_finSum (fun t i=>s t*N t i) (fun _=>0) shr
      rwa [AwgnFieldProjection.finSum_zero] at J
    apply nonnegative_squeeze_zero _ E E0
    · intro t
      exact mul_nonneg (s0 t) (finSum_nonneg _ (ess t))
    · intro t
      unfold P E
      rw [←AwgnFieldProjection.finSum_scale]
      apply AwgnFieldProjection.finSum_le
      intro i
      have J := mul_le_mul_of_nonneg_right (ap t i) (mul_nonneg (s0 t) (show 0≤N t i by have T:=h t i;grind only))
      grind only

theorem dual_cross_deficit_entry_budget {a b d : Nat}
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (α : Fin a→R) (β : Fin b→R) (K : R)
    (α0 : ∀ i,0≤α i) (β0 : ∀ j,0≤β j) (α1 : finSum α=1) (β1 : finSum β=1)
    (cap : ∀ i j,dot (A i) (B j)≤K) :
    let D := K-dot (coordinates A α) (coordinates B β)
    0≤D ∧ ∀ i j,α i*β j*(K-dot (A i) (B j))≤D := by
  intro D
  let E := fun j=>finSum (fun i=>α i*(K-dot (A i) (B j)))
  have h i j : 0≤α i*(K-dot (A i) (B j)) := mul_nonneg (α0 i) (by have C:=cap i j;grind only)
  have e0 j : 0≤E j := finSum_nonneg _ (fun i=>h i j)
  have Z := weighted_centroid_deficit_identity A B α β K α1 β1
  change finSum (fun j=>β j*E j)=D at Z
  have q j : 0≤β j*E j := mul_nonneg (β0 j) (e0 j)
  refine ⟨by rw [←Z]; exact finSum_nonneg _ q,fun i j=>?_⟩
  have u := mul_le_mul_of_nonneg_left (finite_sum_entry_le _ (fun i=>h i j) i) (β0 j)
  have v := finite_sum_entry_le _ q j
  rw [Z] at v
  exact le_trans (by grind only) v

theorem dual_cross_marginal_budget {a b d : Nat}
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (α : Fin a→R) (β : Fin b→R) (K : R)
    (α0 : ∀ i,0≤α i) (β0 : ∀ j,0≤β j) (α1 : finSum α=1) (β1 : finSum β=1)
    (cap : ∀ i j,dot (A i) (B j)≤K) (i : Fin a) :
    α i*(K-dot (A i) (coordinates B β))≤K-dot (coordinates A α) (coordinates B β) := by
  let g := fun i=>K-dot (A i) (coordinates B β)
  have g0 j : 0≤g j := by
    have H := centroid_dot_cap B β (A j) K β1 β0 (fun k=>by rw [dot_comm];exact cap j k)
    rw [dot_comm] at H
    dsimp [g]
    grind only
  have weights : finSum (fun i=>α i*g i)=K-dot (coordinates A α) (coordinates B β) := by
    have E : (fun i=>α i*g i)=(fun i=>K*α i-α i*dot (coordinates B β) (A i)) := by
      funext i
      unfold g
      rw [dot_comm (A i)]
      grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,α1,←AwgnFieldProjection.dot_coordinates,
      dot_comm (coordinates B β)]
    grind only
  have H := finite_sum_entry_le (fun i=>α i*g i) (fun i=>mul_nonneg (α0 i) (g0 i)) i
  rwa [weights] at H

theorem dual_gram_defect_eventually_uniform {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (s : Nat→R) (N : Nat→Fin n→R) (H c : R)
    (cp : 0<c) (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t i*N t j) :
    ∃ J,∀ t,J≤t→∀ i j,realAbs (axisDefect (W t) i j)≤c := by
  have L i j : RealConverges (fun t=>H*((s t*N t i)*(s t*N t j))) 0 := by
    have l := limit_mul _ _ _ _ (shr i) (shr j)
    rw [AwgnFieldToolkit.zero_mul] at l
    have h := limit_mul _ _ _ _ (limit_const H) l
    rwa [AwgnFieldToolkit.mul_zero] at h
  have each i j : ∃ J,∀ t,J≤t→realAbs (axisDefect (W t) i j)≤c := by
    obtain ⟨J,B⟩ := L i j c cp
    refine ⟨J,fun t ht=>?_⟩
    have k := (B t ht).1
    have H := coarse t i j
    grind only
  obtain ⟨J,T⟩ := general_finite_common_tail (fun t i=>∀ j,realAbs (axisDefect (W t) i j)≤c)
    (fun i=>general_finite_common_tail _ (each i))
  exact ⟨J,T⟩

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
