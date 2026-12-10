import AWGNNormalizedReceiverRowBudget
import AWGNExternalOwnerDeficitSum
import AWGNMergeCrossedForcing

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_add finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)

set_option maxHeartbeats 1600000 in
theorem external_owner_deficit_sum_convergent {n : Nat}
    (owned : Fin n→Bool) (p x β N : Nat→Fin n→R) (s d L C A : Nat→R)
    (s0 : ∀ t,0≤s t) (d0 : ∀ t,0≤d t) (L0 : ∀ t,0≤L t)
    (A0 : ∀ t,0≤A t) (C0 : ∀ t,0≤C t)
    (Alim Clim : R) (aL : RealConverges A Alim) (cL : RealConverges C Clim)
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

set_option maxHeartbeats 2000000 in
theorem companion_external_gram_sum {n q d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (U P Y : Nat→Fin d→R) (B : Nat→Fin q→Fin d→R) (β : Nat→Fin q→R)
    (owned : Fin n→Bool) (o : Fin n→Fin q)
    (s L A C : Nat→R) (N : Nat→Fin n→R) (K Alim Clim : R)
    (s0 : ∀ t,0≤s t) (L0 : ∀ t,0≤L t) (A0 : ∀ t,0≤A t) (C0 : ∀ t,0≤C t)
    (aL : RealConverges A Alim) (cL : RealConverges C Clim)
    (shr : RealConverges (fun t=>s t*s t*L t) 0)
    (bp : ∀ t i,0<β t i) (mass : ∀ t,finSum (β t)=1)
    (cap : ∀ t i,dot (U t) (B t i)≤K)
    (inside : ∀ t i,owned i=true→0≤N t i ∧ N t i≤L t*β t (o i) ∧
      realAbs (dot (P t) (W t i))≤A t*s t*(K-dot (U t) (B t (o i))) ∧
      realAbs (projectionCoefficients (W t) (hW t) (Y t) i)≤C t*s t*N t i)
    (out : ∀ i,owned i=false→RealConverges
      (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hW t) (Y t) i) 0) :
    let D := fun t=>K-dot (U t) (coordinates (B t) (β t))
    ∃ a b : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧ RealConverges b 0 ∧
      ∀ t,realAbs (companionOwnerCharge (W t) (hW t) (P t) (Y t))≤a t*D t+b t := by
  intro D
  have b0 t j := le_of_lt (bp t j)
  have g0 t j : 0≤K-dot (U t) (B t j) := by have H:=cap t j;grind only
  have gap t : finSum (fun j=>β t j*(K-dot (U t) (B t j)))=D t := by
    dsimp [D]
    rw [dot_comm (U t) (coordinates (B t) (β t))]
    have h t j : dot (U t) (B t j)=dot (B t j) (U t) := dot_comm _ _
    simp only [h]
    exact convex_deficit_identity_receiver (B t) (U t) (β t) K (mass t)
  have D0 t : 0≤D t := by
    rw [←gap]
    exact AwgnFieldProjection.finSum_nonneg _ (fun j=>mul_nonneg (b0 t j) (g0 t j))
  have M t j : β t j*(K-dot (U t) (B t j))≤D t := by
    rw [←gap]
    exact finite_sum_entry_le _ (fun j=>mul_nonneg (b0 t j) (g0 t j)) j
  apply external_owner_deficit_sum_convergent owned (fun t i=>dot (P t) (W t i))
    (fun t i=>projectionCoefficients (W t) (hW t) (Y t) i) (fun t i=>β t (o i)) N s D L C A
    s0 D0 L0 A0 C0 Alim Clim aL cL shr _ out
  intro t i ht
  obtain ⟨N0,nb,r,c⟩ := inside t i ht
  refine ⟨bp t _,N0,nb,?_,c⟩
  have r' : realAbs (dot (P t) (W t i))≤ A t*1*s t*(K-dot (U t) (B t (o i))) := by
    simpa only [Lean.Grind.Semiring.mul_one] using r
  have Lr := crossed_forcing_one_marginal _ (s t) (A t) 1 (β t (o i)) (D t) _
    (bp t _) (s0 t) (A0 t) (by grind only) r' (M t _)
  have eq : A t*((1*s t*D t)/β t (o i))=A t*s t*D t/β t (o i) := by grind only
  rwa [eq] at Lr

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
