import AWGNPhysicalOwnRows
import AWGNTwoMacroLineRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_sub coordinates finSum finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

/-- Two successive own-frame corrections. The second is charged to the
first residual's external-axis bound, so no additional mixed error
or lower bound on the raw crossed score is needed. -/
theorem two_owner_external_cross_error {b r d : Nat}
    (U P V : Fin d→R) (Y : Fin b→Fin d→R)
    (β : Fin b→R) (β0 : ∀ i,0≤β i) (β1 : finSum β=1)
    (W : Fin r→Fin d→R) (c : Fin r→R) (owner : Fin r→Fin b)
    (K a e B : R) (_a0 : 0≤a) (e0 : 0≤e) (B0 : 0≤B)
    (vEq : V=coordinates Y β) (cap : ∀ i,dot U (Y i)≤K)
    (aerr : ∀ i,realAbs (dot U (Y i)-dot P (Y i))≤a*(K-dot U (Y i)))
    (axis : ∀ i,realAbs (dot P (W i))≤e*(K-dot U (Y (owner i))))
    (coef : ∀ i,realAbs (c i)≤B*β (owner i)) :
    let Q := fun j=>V j-coordinates W c j
    dot U V≤K ∧ realAbs (dot U V-dot P Q)≤(a+B*e*(r:R))*(K-dot U V) := by
  intro Q
  let D := fun i=>K-dot U (Y i)
  have D0 i : 0≤D i := by have E:=cap i;dsimp [D];grind only
  have gap : finSum (fun i=>β i*D i)=K-dot U V := by
    rw [vEq]
    have E : (fun i=>β i*D i)=(fun i=>K*β i-β i*dot U (Y i)) := by
      funext i;dsimp [D];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,β1,←AwgnFieldProjection.dot_coordinates]
    grind only
  have NN := finSum_nonneg (fun i=>β i*D i) (fun i=>mul_nonneg (β0 i) (D0 i))
  rw [gap] at NN
  have Aerr : realAbs (dot U V-dot P V)≤a*(K-dot U V) := by
    have E : dot U V-dot P V=finSum (fun i=>β i*(dot U (Y i)-dot P (Y i))) := by
      rw [vEq,AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_sub]
      congr 1
      funext i
      grind only
    rw [E,←gap,←AwgnFieldProjection.finSum_scale]
    exact abs_sum_of_caps _ _ (fun i=>by
      rw [site_abs_mul_nonnegative _ _ (β0 i)]
      have H := mul_le_mul_of_nonneg_left (aerr i) (β0 i)
      dsimp [D]
      grind only)
  have each i : realAbs (c i*dot P (W i))≤B*e*(K-dot U V) := by
    have H := abs_product_of_caps _ _ _ _ (coef i) (axis i)
    have M := finite_sum_entry_le (fun j=>β j*D j) (fun j=>mul_nonneg (β0 j) (D0 j)) (owner i)
    rw [gap] at M
    have Z := mul_le_mul_of_nonneg_left M (mul_nonneg B0 e0)
    dsimp [D] at Z
    exact le_trans H (by grind only)
  have Berr := abs_sum_of_caps _ _ each
  rw [finSum_const_real,←AwgnFieldProjection.dot_coordinates] at Berr
  have ident : dot U V-dot P Q=(dot U V-dot P V)+dot P (coordinates W c) := by
    dsimp [Q]
    rw [dot_sub]
    grind only
  constructor
  · grind only
  · rw [ident]
    have F := realAbs_bounds (dot U V-dot P V)
    have G := realAbs_bounds (dot P (coordinates W c))
    unfold realAbs
    split <;> grind only

set_option maxHeartbeats 900000 in
theorem two_owner_external_cross_tail {b r d : Nat}
    (U P : Nat→Fin d→R) (Y : Nat→Fin b→Fin d→R)
    (β : Nat→Fin b→R) (β0 : ∀ t i,0≤β t i) (β1 : ∀ t,finSum (β t)=1)
    (W : Nat→Fin r→Fin d→R) (c : Nat→Fin r→R) (o : Fin r→Fin b)
    (K L : R) (a s D B : Nat→R)
    (a0 : ∀ t,0≤a t) (s0 : ∀ t,0≤s t) (D0 : ∀ t,0≤D t) (B0 : ∀ t,0≤B t)
    (al : RealConverges a 0) (DL : RealConverges D L)
    (BL : RealConverges (fun t=>s t*s t*B t) 0)
    (cap : ∀ t i,dot (U t) (Y t i)≤K)
    (err : ∀ t i,realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (ax : ∀ t i,realAbs (dot (P t) (W t i))≤(s t*D t)*(K-dot (U t) (Y t (o i))))
    (co : ∀ t i,realAbs (c t i)≤(s t*B t)*β t (o i)) :
    let V := fun t=>coordinates (Y t) (β t)
    let Q := fun t j=>V t j-coordinates (W t) (c t) j
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
  intro V Q
  let E := fun t=>a t+(s t*B t)*(s t*D t)*(r:R)
  have pt t := two_owner_external_cross_error (U t) (P t) (V t) (Y t) (β t) (β0 t) (β1 t)
    (W t) (c t) o K (a t) (s t*D t) (s t*B t) (a0 t) (mul_nonneg (s0 t) (D0 t))
    (mul_nonneg (s0 t) (B0 t)) rfl (cap t) (err t) (ax t) (co t)
  have CL := limit_mul _ _ _ _ BL DL
  rw [AwgnFieldToolkit.zero_mul] at CL
  have RL := limit_mul _ _ _ _ CL (limit_const (r:R))
  rw [AwgnFieldToolkit.zero_mul] at RL
  have FL : RealConverges E 0 := by
    have H := limit_add _ _ _ _ al RL
    have X : (fun t=>a t+(s t*s t*B t*D t)*(r:R))=E := by funext t;dsimp [E];grind only
    rw [AwgnFieldToolkit.zero_add,X] at H
    exact H
  refine ⟨fun t=>(pt t).1,E,fun _=>0,?_,fun _=>AwgnFieldToolkit.le_refl,FL,limit_const 0,?_⟩
  · intro t
    have Z := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (B0 t)) (mul_nonneg (s0 t) (D0 t))) (nat_real_nonnegative r)
    have T := a0 t
    dsimp [E]
    grind only
  · intro t
    rw [AwgnFieldToolkit.add_zero]
    exact (pt t).2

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
