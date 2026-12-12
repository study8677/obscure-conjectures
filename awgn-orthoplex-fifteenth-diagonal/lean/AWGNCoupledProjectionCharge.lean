import AWGNInactiveMaskedSubsystem
import AWGNDualFiniteReceiverBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 4000000 in
/-- Transfer all normalized receiver scores at once. Outside-coefficient
bounds are at the first virtual scale; the inactive rows are solved at
their own inverse-profile scales. -/
theorem coupled_projection_charge_from_row_bounds {n k : Nat}
    (inactive : Fin n→Bool) (b rhs x : Nat→Fin n→R)
    (E : Nat→Fin n→Fin n→R) (recv : Nat→Fin k→Fin n→R)
    (s T f : Nat→R) (C : R)
    (bp : ∀ t i,0<b t i) (s0 : ∀ t,0≤s t) (T0 : ∀ t,0≤T t) (f0 : ∀ t,0≤f t) (C0 : 0≤C)
    (sl : RealConverges s 0) (fl : RealConverges f 0)
    (bi : ∀ i,RealConverges (fun t=>s t/b t i) 0)
    (coarse : ∀ t i j,realAbs (E t i j)≤(C*(s t*s t))*(1/b t i)*(1/b t j))
    (force : ∀ t i,inactive i=true→b t i*realAbs (rhs t i)≤C*s t*T t)
    (out : ∀ t i j,inactive i=true→inactive j=false→
      b t i*realAbs (E t i j*x t j)≤f t*(C*s t*T t+C*(s t*s t)))
    (recvB : ∀ t q i,inactive i=true→realAbs (recv t q i)≤C*s t/b t i)
    (recvOut : ∀ t q i,inactive i=false→realAbs (x t i*recv t q i)≤f t*(C*T t+C))
    (eq : ∀ t i,x t i=rhs t i+finSum (fun j=>E t i j*x t j)) :
    ∃ J : Nat,∃ e a : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤a t) ∧
      RealConverges e 0 ∧ RealConverges a 0 ∧
      ∀ t q,realAbs (finSum (fun i=>x (t+J) i*recv (t+J) q i))≤e t*T (t+J)+a t := by
  obtain ⟨J,JH⟩ := inactive_inverse_profile_gram_small E b s C bp C0 s0 bi coarse inactive
  obtain ⟨B,Bp,BB⟩ := dual_global_positive_bound_of_convergence f 0 fl
  let L := 2*C*(1+(n:R)*(1+B))+C
  have L0 : 0≤L := by
    have H:=mul_nonneg (nat_real_nonnegative n) (le_of_lt Bp)
    have M:=mul_nonneg (nat_real_nonnegative n) (show (0:R)≤1+B by grind only)
    have K:=mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) C0) (show (0:R)≤1+(n:R)*(1+B) by grind only)
    dsimp [L];grind only
  have CL : C≤L := by
    have K:=mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) C0)
      (show (0:R)≤1+(n:R)*(1+B) by
        have H:=mul_nonneg (nat_real_nonnegative n) (show (0:R)≤1+B by grind only);grind only)
    dsimp [L];grind only
  have absBound t : f t≤B := by have H:=BB t;have G:=realAbs_bounds (f t);grind only
  have sbnd (t : Nat) (ht : J≤t) i (I : inactive i=true) :
      b t i*realAbs (x t i)≤L*s t*T t+(s t*s t)*(L*f t) := by
    have A := inactive_masked_subsystem_charge inactive (b t) (rhs t) (x t) (E t)
      (C*s t*T t) (f t*(C*s t*T t+C*(s t*s t))) (1/2)
      (mul_nonneg (mul_nonneg C0 (s0 t)) (T0 t)) (by
        have E := mul_nonneg (mul_nonneg C0 (s0 t)) (T0 t)
        have X := mul_nonneg C0 (mul_nonneg (s0 t) (s0 t))
        exact mul_nonneg (f0 t) (by grind only))
      (by grind only) AwgnFieldToolkit.le_refl (bp t) (force t) (out t) (JH t ht) (eq t) i I
    have a : 2*C*(n:R)≤L := by
      have Q := mul_nonneg (nat_real_nonnegative n) (le_of_lt Bp)
      have R := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) C0) Q
      dsimp [L];grind only
    have c : 2*C*(1+(n:R)*f t)≤L := by
      have U := mul_le_mul_of_nonneg_left (absBound t) (nat_real_nonnegative n)
      have V := mul_le_mul_of_nonneg_left U (mul_nonneg (show (0:R)≤2 by grind only) C0)
      have NN := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) C0) (nat_real_nonnegative n)
      dsimp [L];grind only
    have W := mul_le_mul_of_nonneg_right a (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (f0 t))
    have V := mul_le_mul_of_nonneg_right c (mul_nonneg (s0 t) (T0 t))
    exact le_trans A (by grind only)
  let sq := fun t=>finSum (fun i=>(s t/b t i)*(s t/b t i))
  have sqL : RealConverges sq 0 := by
    have g i := limit_mul _ _ _ _ (bi i) (bi i)
    simp only [AwgnFieldToolkit.zero_mul] at g
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum _ (fun _=>0) g
  have sq0 t : 0≤sq t := by
    apply AwgnFieldProjection.finSum_nonneg
    intro i
    have B := mul_nonneg (s0 t) (le_of_lt (inverse_positive_of_positive _ (bp t i)))
    have H : 0≤s t/b t i := by grind only
    exact mul_nonneg H H
  let es := fun t=>(L*L)*sq t+((n:R)*C)*f t
  let abs := fun t=>(L*L)*sq t*(s t*f t)+((n:R)*C)*f t
  have esL : RealConverges es 0 := by
    have U := limit_add _ _ _ _ (dual_scale_const_limit _ (L*L) sqL) (dual_scale_const_limit _ ((n:R)*C) fl)
    rwa [AwgnFieldToolkit.add_zero] at U
  have absL : RealConverges abs 0 := by
    have F := limit_mul _ _ _ _ sl fl
    rw [AwgnFieldToolkit.zero_mul] at F
    have X := limit_mul _ _ _ _ (dual_scale_const_limit _ (L*L) sqL) F
    rw [AwgnFieldToolkit.zero_mul] at X
    have U := limit_add _ _ _ _ X (dual_scale_const_limit _ ((n:R)*C) fl)
    rwa [AwgnFieldToolkit.add_zero] at U
  have es0 t : 0≤es t := by
    have A := mul_nonneg (mul_nonneg L0 L0) (sq0 t)
    have B := mul_nonneg (mul_nonneg (nat_real_nonnegative n) C0) (f0 t)
    dsimp [es];grind only
  have abs0 t : 0≤abs t := by
    have A := mul_nonneg (mul_nonneg (mul_nonneg L0 L0) (sq0 t)) (mul_nonneg (s0 t) (f0 t))
    have B := mul_nonneg (mul_nonneg (nat_real_nonnegative n) C0) (f0 t)
    dsimp [abs];grind only
  refine ⟨J,fun t=>es (t+J),fun t=>abs (t+J),fun t=>es0 _,fun t=>abs0 _,
    convergence_after_common_tail _ _ esL J,convergence_after_common_tail _ _ absL J,fun t q=>?_⟩
  let τ := t+J
  have τ0 : J≤τ := by dsimp [τ];omega
  let y := fun i=>if inactive i then x τ i else 0
  let z := fun i=>if inactive i then 0 else x τ i*recv τ q i
  have zeroAbs : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  have ca i : b τ i*realAbs (y i)≤L*s τ*T τ+(s τ*s τ)*(L*f τ) := by
    cases I:inactive i
    · simp only [y,I,Bool.false_eq_true,ite_false,zeroAbs,AwgnFieldToolkit.mul_zero]
      have P := mul_nonneg (mul_nonneg L0 (s0 τ)) (T0 τ)
      have Q := mul_nonneg (mul_nonneg (s0 τ) (s0 τ)) (mul_nonneg L0 (f0 τ))
      grind only
    · simpa only [y,I,ite_true] using sbnd τ τ0 i I
  let r := fun i=>if inactive i then recv τ q i else 0
  have rr i : realAbs (r i)≤L*s τ/b τ i := by
    have E := mul_le_mul_of_nonneg_right CL (mul_nonneg (s0 τ) (le_of_lt (inverse_positive_of_positive _ (bp τ i))))
    cases I:inactive i
    · simp only [r,I,Bool.false_eq_true,ite_false,zeroAbs]
      have H := mul_nonneg (mul_nonneg L0 (s0 τ)) (le_of_lt (inverse_positive_of_positive _ (bp τ i)))
      grind only
    · simp only [r,I,ite_true]
      have H:=recvB τ q i I
      exact le_trans H (by grind only)
  have H := inactive_owner_normalized_score_charge y r (b τ) (s τ) (T τ) L
    (fun _=>(s τ*s τ)*(L*f τ)) (bp τ) (s0 τ) (T0 τ) L0
    (fun _=>mul_nonneg (mul_nonneg (s0 τ) (s0 τ)) (mul_nonneg L0 (f0 τ))) ca rr
  have HZ : realAbs (finSum z)≤(n:R)*(f τ*(C*T τ+C)) := by
    have H := abs_sum_of_caps z (fun _=>f τ*(C*T τ+C)) (fun i=>by
      cases I:inactive i
      · simpa only [z,I,Bool.false_eq_true,ite_false] using recvOut τ q i I
      · simp only [z,I,ite_true,zeroAbs]
        have G := mul_nonneg C0 (T0 τ)
        exact mul_nonneg (f0 τ) (by grind only))
    rwa [finSum_const_real] at H
  have total : (fun i=>x τ i*recv τ q i)=(fun i=>y i*r i+z i) := by
    funext i;cases I:inactive i <;>
      simp only [y,r,z,I,Bool.false_eq_true,ite_false,ite_true,AwgnFieldToolkit.zero_mul,
        AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero]
  change realAbs (finSum (fun i=>x τ i*recv τ q i))≤es τ*T τ+abs τ
  rw [total,AwgnFieldProjection.finSum_add]
  have tri (a b : R) : realAbs (a+b)≤realAbs a+realAbs b := by
    have H:=realAbs_bounds a
    have J:=realAbs_bounds b
    unfold realAbs
    split <;> grind only
  have H' := tri (finSum (fun i=>y i*r i)) (finSum z)
  rw [AwgnFieldProjection.finSum_scale] at H
  have e2 : (fun i=>(L*s τ/(b τ i*b τ i))*((s τ*s τ)*(L*f τ)))=
      (fun i=>((L*L)*(s τ*f τ))*((s τ/b τ i)*(s τ/b τ i))) := by
    funext i
    have Bp := bp τ i
    have Z := div_mul_cancel (a:=L*s τ) (show b τ i*b τ i≠0 by
      have H:=AwgnFieldToolkit.mul_pos Bp Bp;grind only)
    have Q := div_mul_cancel (a:=s τ) (show b τ i≠0 by grind only)
    have B := div_mul_cancel (a:=1) (show b τ i*b τ i≠0 by
      have H:=AwgnFieldToolkit.mul_pos Bp Bp;grind only)
    have P := congrArg (fun x:R=>x*(1/(b τ i*b τ i))) (show
        ((L*s τ/(b τ i*b τ i))*((s τ*s τ)*(L*f τ)))*(b τ i*b τ i)=
        (((L*L)*(s τ*f τ))*((s τ/b τ i)*(s τ/b τ i)))*(b τ i*b τ i) by grind only)
    grind only
  rw [e2,AwgnFieldProjection.finSum_scale] at H
  change realAbs (finSum (fun i=>y i*r i))≤(L*L)*sq τ*T τ+((L*L)*(s τ*f τ))*sq τ at H
  exact le_trans H' (by dsimp only [es,abs];grind only)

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
