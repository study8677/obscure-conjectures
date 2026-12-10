import AWGNVanishingOwnerRowCoupling

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_add finSum_scale)
open AwgnFieldToolkit (div_mul_cancel mul_nonneg le_of_lt mul_le_mul_of_nonneg_left)

theorem external_owner_row_deficit_charge (p x s d β N L A C : R)
    (s0 : 0≤s) (_d0 : 0≤d) (βp : 0<β) (_N0 : 0≤N)
    (_L0 : 0≤L) (_A0 : 0≤A) (C0 : 0≤C)
    (hs : realAbs p≤A*s*d/β) (hc : realAbs x≤C*s*N) (den : N≤L*β) :
    realAbs (p*x)≤(A*C*(s*s*L))*d := by
  have H := abs_product_of_caps _ _ _ _ hs hc
  have Q := div_mul_cancel (a:=A*s*d) (show β≠0 by grind only)
  have z0 : 0≤A*s*d/β := by
    have ex := realAbs_bounds p
    grind only
  have K := mul_le_mul_of_nonneg_left den (mul_nonneg (mul_nonneg z0 C0) s0)
  exact AwgnFieldToolkit.le_trans H (by grind only)

set_option maxHeartbeats 1600000 in
theorem sum_external_owner_deficit_charge {n : Nat}
    (owned : Fin n→Bool) (p x β N : Nat→Fin n→R) (s d L C A : Nat→R)
    (s0 : ∀ t,0≤s t) (d0 : ∀ t,0≤d t) (L0 : ∀ t,0≤L t)
    (A0 : ∀ t,0≤A t) (C0 : ∀ t,0≤C t)
    (aL : RealConverges A (A 0)) (cL : RealConverges C (C 0))
    (shr : RealConverges (fun t=>s t*s t*L t) 0)
    (inside : ∀ t i,owned i=true→0<β t i ∧ 0≤N t i ∧ N t i≤L t*β t i ∧
        realAbs (p t i)≤A t*s t*d t/β t i ∧ realAbs (x t i)≤C t*s t*N t i)
    (out : ∀ i,owned i=false→RealConverges (fun t=>p t i*x t i) 0) :
    ∃ a b : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧ RealConverges b 0 ∧
      ∀ t,realAbs (finSum (fun i=>p t i*x t i))≤a t*d t+b t := by
  let a := fun t=>((n:R)*(A t*C t))*(s t*s t*L t)
  let b := fun t=>finSum (fun i=>if owned i then 0 else realAbs (p t i*x t i))
  have a0 t : 0≤a t := by
    unfold a
    refine mul_nonneg (mul_nonneg ?_ (mul_nonneg (A0 t) (C0 t))) (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t))
    grind only
  have b0 t : 0≤b t := by
    apply AwgnFieldProjection.finSum_nonneg
    intro i
    split
    · exact AwgnFieldToolkit.le_refl
    · have H := realAbs_bounds (p t i*x t i)
      grind only
  have al : RealConverges a 0 := by
    have H := limit_mul _ _ _ _
      (limit_mul _ _ _ _ (limit_const (n:R)) (limit_mul _ _ _ _ aL cL)) shr
    simpa only [AwgnFieldToolkit.mul_zero] using H
  have bl : RealConverges b 0 := by
    have localL i : RealConverges (fun t=>if owned i then 0 else realAbs (p t i*x t i)) 0 := by
      cases h:owned i
      · simpa only [h, Bool.false_eq_true, ↓reduceIte] using realAbs_limit_zero _ (out i h)
      · simpa only [h, ↓reduceIte] using limit_const (0:R)
    have L := limit_finSum _ _ localL
    rwa [AwgnFieldProjection.finSum_zero] at L
  refine ⟨a,b,a0,b0,al,bl,fun t=>?_⟩
  have cap i : realAbs (p t i*x t i)≤
      ((A t*C t*(s t*s t*L t))*d t) + (if owned i then 0 else realAbs (p t i*x t i)) := by
    cases h:owned i
    · have L := mul_nonneg (mul_nonneg (mul_nonneg (A0 t) (C0 t))
        (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t))) (d0 t)
      simp only [Bool.false_eq_true,↓reduceIte]
      grind only
    · obtain ⟨hp,hN,hL,hh,hc⟩ := inside t i h
      simpa only [h,↓reduceIte,AwgnFieldToolkit.add_zero] using
        external_owner_row_deficit_charge _ _ _ _ _ _ _ _ _ (s0 t) (d0 t) hp hN (L0 t) (A0 t) (C0 t) hh hc hL
  have M := abs_sum_of_caps _ _ cap
  rw [finSum_add,finSum_const_real] at M
  change _≤_+b t at M
  unfold a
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
