import AWGNInactiveUnitCoefficientLimit
import AWGNCompanionFullProjectionTransfer
import AWGNScaledRowRelativeScoreTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 2800000 in
theorem finite_receiver_after_inactive_unit_solve {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (A : Fin n→Option (Fin a)) (dead : Fin n→Bool)
    (θ : Nat→Fin a→R) (s eps : Nat→R) (K C B : R)
    (sp : ∀ t,0<s t) (e0 : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (C0 : 0≤C) (B0 : 0≤B)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (cap : ∀ t i,dot (Z t i) (F t)≤K)
    (axis : ∀ t i j,dead i=false→A i=some j→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (bound : ∀ t i,realAbs (dot (W t i) (F t))≤B) :
    let U := fun t=>coordinates (Z t) (θ t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ t i j,dead i=false→A i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,dead i=false→A i=none→realAbs (x t i)≤eps t) →
    (∀ i,dead i=true→RealConverges (fun t=>realAbs (x t i)) 0) →
    RelativeScoreTail (fun t=>dot (U t) (F t))
      (fun t=>dot (orthogonalResidual (W t) (hw t) (U t)) (orthogonalResidual (W t) (hw t) (F t))) K := by
  intro U x ax fx deadL
  let v := fun t i=>if dead i then realAbs (x t i) else eps t
  let e := fun t=>((n:R)*C)*eps t
  let h := fun t=>B*finSum (v t)
  have c0 t : 0≤K-dot (U t) (F t) := by have H:=centroid_dot_cap (Z t) (θ t) (F t) K (θ1 t) (θ0 t) (cap t);grind only
  have G t : K-dot (U t) (F t)=finSum (fun i=>θ t i*(K-dot (Z t i) (F t))) := by
    rw [dot_comm (U t)]
    dsimp only [U]
    rw [AwgnFieldProjection.dot_coordinates]
    have E : (fun i=>θ t i*(K-dot (Z t i) (F t)))=(fun i=>K*θ t i-θ t i*dot (F t) (Z t i)) := by
      funext i;rw [dot_comm (F t)];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,θ1];grind only
  have V t j : θ t j*(K-dot (Z t j) (F t))≤K-dot (U t) (F t) := by
    rw [G]
    have Q j : 0≤θ t j*(K-dot (Z t j) (F t)) := mul_nonneg (θ0 t j) (by have H:=cap t j;grind only)
    exact nonnegative_finSum_term_le _ Q j
  have v0 t i : 0≤v t i := by
    cases I:dead i
    · simpa only [v,I,Bool.false_eq_true,ite_false] using e0 t
    · simpa only [v,I,ite_true] using (realAbs_bounds (x t i)).1
  have vL i : RealConverges (fun t=>v t i) 0 := by
    cases I:dead i
    · simpa only [v,I,Bool.false_eq_true,ite_false] using eL
    · simpa only [v,I,ite_true] using deadL i I
  have FF : RealConverges (fun t=>finSum (v t)) 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum v (fun _=>0) vL
  refine ⟨fun t=>by have H:=c0 t;grind only,e,h,fun t=>mul_nonneg (mul_nonneg (nat_real_nonnegative n) C0) (e0 t),
    fun t=>mul_nonneg B0 (AwgnFieldProjection.finSum_nonneg _ (v0 t)),dual_scale_const_limit _ _ eL,
    dual_scale_const_limit _ _ FF,fun t=>?_⟩
  have E := full_projection_score_owner_sum (W t) (hw t) (F t) (U t)
  rw [dot_comm (F t),dot_comm (orthogonalResidual (W t) (hw t) (F t))] at E
  rw [E]
  change realAbs (finSum (fun i=>dot (F t) (W t i)*x t i))≤_
  have per i : realAbs (dot (F t) (W t i)*x t i)≤C*eps t*(K-dot (U t) (F t))+B*v t i := by
    have z0 := mul_nonneg (mul_nonneg C0 (e0 t)) (c0 t)
    have b0 := mul_nonneg B0 (v0 t i)
    rw [dot_comm (F t)]
    cases I:dead i
    · cases O:A i with
      | none =>
        have H := abs_product_of_caps _ _ _ _ (bound t i) (fx t i I O)
        simp only [v,I,Bool.false_eq_true,ite_false]
        exact le_trans H (by grind only)
      | some j =>
        have H := abs_product_of_caps _ _ _ _ (axis t i j I O) (ax t i j I O)
        have L := div_mul_cancel (a:=θ t j) (show s t≠0 by have H:=sp t;grind only)
        have J := mul_le_mul_of_nonneg_left (V t j) (mul_nonneg C0 (e0 t))
        calc
          _ ≤ (C*s t*(K-dot (Z t j) (F t)))*(eps t*(θ t j/s t)) := H
          _ = (C*eps t)*(θ t j*(K-dot (Z t j) (F t))) := by grind only
          _ ≤ (C*eps t)*(K-dot (U t) (F t)) := J
          _ ≤ _ := by grind only
    · have H := abs_product_of_caps _ _ _ _ (bound t i) (show realAbs (x t i)≤realAbs (x t i) from AwgnFieldToolkit.le_refl)
      simp only [v,I,ite_true]
      exact le_trans H (by grind only)
  have H := abs_sum_of_caps _ _ per
  rw [AwgnFieldProjection.finSum_add,finSum_const_real,AwgnFieldProjection.finSum_scale] at H
  exact le_trans H (by dsimp only [e,h];grind only)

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
