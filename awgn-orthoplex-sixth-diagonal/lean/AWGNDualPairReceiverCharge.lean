import AWGNRowRescaledGramSolve
import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates finSum finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Pairwise owner costs use the same deficit as the corresponding
weighted macro. This does not require comparable owner weights. -/
theorem one_group_receiver_charge {a r d : Nat}
    (W : Fin r→Fin d→R) (Y : Fin a→Fin d→R) (Z : Fin d→R)
    (o : Fin r→Fin a) (α : Fin a→R) (c : Fin r→R)
    (K s lam e : R) (lam0 : 0≤lam) (e0 : 0≤e)
    (α0 : ∀ i,0<α i) (α1 : finSum α=1)
    (Ycap : ∀ i,dot (Y i) Z≤K)
    (ax : ∀ i,realAbs (dot Z (W i))≤s*(K-dot (Y (o i)) Z))
    (rate : ∀ i,realAbs (c i)*s≤lam*e*α (o i)) :
    realAbs (dot Z (coordinates W c))≤(r:R)*lam*e*(K-dot (coordinates Y α) Z) := by
  let D := fun i=>K-dot (Y i) Z
  have d0 i : 0≤D i := by have P:=Ycap i;dsimp [D];grind only
  have DV : finSum (fun i=>α i*D i)=K-dot (coordinates Y α) Z := by
    have E : (fun i=>α i*D i)=(fun i=>K*α i-α i*dot Z (Y i)) := by
      funext i;dsimp [D];rw [AwgnFieldProjection.dot_comm Z];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,α1,←dot_coordinates,
      AwgnFieldProjection.dot_comm Z]
    grind only
  have each i : realAbs (c i*dot Z (W i))≤lam*e*(K-dot (coordinates Y α) Z) := by
    have P := abs_product_of_caps (c i) (dot Z (W i)) (realAbs (c i))
      (s*D (o i)) AwgnFieldToolkit.le_refl (ax i)
    have L := mul_le_mul_of_nonneg_right (rate i) (d0 (o i))
    have H := finite_sum_entry_le (fun i=>α i*D i) (fun i=>mul_nonneg (AwgnFieldToolkit.le_of_lt (α0 i)) (d0 i)) (o i)
    rw [DV] at H
    have T := mul_le_mul_of_nonneg_left H (mul_nonneg lam0 e0)
    exact le_trans P (by grind only)
  have Q := abs_sum_of_caps _ _ each
  rw [finSum_const_real] at Q
  rw [dot_coordinates]
  exact le_trans Q (by grind only)

/-- An arbitrary dominance factor can be charged to the corrected
four-source raw score's own deficit. -/
theorem dominant_convex_deficit_charge {a b d : Nat}
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (Z : Fin d→R)
    (α θ : Fin a→R) (β γ : Fin b→R) (K lam mu L : R)
    (_L0 : 0≤L) (_lam0 : 0≤lam) (_mu0 : 0≤mu)
    (a1 : finSum α=1) (b1 : finSum β=1) (w1 : finSum θ+finSum γ=1)
    (aCap : ∀ i,dot (A i) Z≤K) (bCap : ∀ i,dot (B i) Z≤K)
    (Awt : ∀ i,lam*α i≤L*θ i) (Bwt : ∀ i,mu*β i≤L*γ i) :
    lam*(K-dot (coordinates A α) Z)+mu*(K-dot (coordinates B β) Z)≤
      L*(K-(dot (coordinates A θ) Z+dot (coordinates B γ) Z)) := by
  have credit {n : Nat} (X : Fin n→Fin d→R) (a : Fin n→R) :
      finSum (fun i=>a i*(K-dot (X i) Z))=K*finSum a-dot (coordinates X a) Z := by
    have E : (fun i=>a i*(K-dot (X i) Z))=(fun i=>K*a i-a i*dot Z (X i)) := by
      funext i;rw [AwgnFieldProjection.dot_comm Z];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,←dot_coordinates,
      AwgnFieldProjection.dot_comm Z]
  have EA := AwgnFieldProjection.finSum_le (fun i=>(lam*α i)*(K-dot (A i) Z))
    (fun i=>(L*θ i)*(K-dot (A i) Z)) (fun i=>mul_le_mul_of_nonneg_right (Awt i) (by have H:=aCap i;grind only))
  have EB := AwgnFieldProjection.finSum_le (fun i=>(mu*β i)*(K-dot (B i) Z))
    (fun i=>(L*γ i)*(K-dot (B i) Z)) (fun i=>mul_le_mul_of_nonneg_right (Bwt i) (by have H:=bCap i;grind only))
  have out {n : Nat} (X : Fin n→Fin d→R) (a : Fin n→R) (s : R) :
      finSum (fun i=>(s*a i)*(K-dot (X i) Z))=s*(K*finSum a-dot (coordinates X a) Z) := by
    have E : (fun i=>(s*a i)*(K-dot (X i) Z))=(fun i=>s*(a i*(K-dot (X i) Z))) := by funext i;grind only
    rw [E,AwgnFieldProjection.finSum_scale,credit]
  rw [out,out,a1] at EA
  rw [out,out,b1] at EB
  have J := congrArg (fun x:R=>L*K*x) w1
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
