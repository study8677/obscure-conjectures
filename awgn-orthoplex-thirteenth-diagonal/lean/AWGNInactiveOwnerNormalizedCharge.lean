import AWGNCoupledNormalizedDeficitRecovery
import AWGNScaledRowAsymptoticReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel le_trans)

private theorem inactive_normalized_charge_entry (x v s b D e C : R)
    (bp : 0<b) (s0 : 0≤s) (_D0 : 0≤D) (_e0 : 0≤e) (C0 : 0≤C)
    (coef : b*realAbs x≤C*s*D+e)
    (recv : realAbs v≤C*s/b) :
    realAbs (x*v)≤(C*C)*((s/b)*(s/b))*D+(C*s/(b*b))*e := by
  let q := s/b
  have e1 : q*b=s := div_mul_cancel (by grind only)
  let T := C*s/(b*b)
  have Bp:=AwgnFieldToolkit.mul_pos bp bp
  have Z : T*(b*b)=C*s := div_mul_cancel (by grind only)
  have abs0 := (realAbs_bounds x).1
  have q0 : 0≤q := by
    have H := mul_nonneg s0 (le_of_lt (inverse_positive_of_positive _ bp))
    dsimp [q];grind only
  have T0 : 0≤T := by
    have H := mul_nonneg (mul_nonneg C0 s0) (le_of_lt (inverse_positive_of_positive _ Bp))
    dsimp [T];grind only
  have Re : C*s/b=C*q := by
    have H := div_mul_cancel (a:=C*s) (show b≠0 by grind only)
    have E := congrArg (fun z:R=>z*(1/b)) H
    have Q := div_mul_cancel (a:=1) (show b≠0 by grind only)
    grind only
  rw [Re] at recv
  have B := abs_product_of_caps x v (realAbs x) (C*q) AwgnFieldToolkit.le_refl recv
  have K := mul_le_mul_of_nonneg_right coef T0
  have qB : T*b=C*q := by
    have H := div_mul_cancel (a:=1) (show b≠0 by grind only)
    have X := congrArg (fun z:R=>z*(1/b)) Z
    have Y := congrArg (fun z:R=>C*z) e1
    grind only
  have I : T*(C*s)=(C*C)*(q*q) := by
    calc
      _ = (T*b)*(C*q) := by grind only
      _ = _ := by rw [qB];grind only
  exact le_trans B (by change realAbs x*(C*q)≤(C*C)*(q*q)*D+T*e;grind only)

set_option maxHeartbeats 1600000 in
/-- Convert a bound on each rescaled inactive coefficient into simultaneous
normalized score charges. The absolute remainder stays explicit. -/
theorem inactive_owner_normalized_score_charge {n : Nat}
    (coef recv b : Fin n→R) (s gap C : R) (err : Fin n→R)
    (bp : ∀ i,0<b i) (s0 : 0≤s) (gap0 : 0≤gap) (C0 : 0≤C)
    (e0 : ∀ i,0≤err i)
    (cc : ∀ i,b i*realAbs (coef i)≤C*s*gap+err i)
    (rr : ∀ i,realAbs (recv i)≤C*s/b i) :
    realAbs (finSum (fun i=>coef i*recv i))≤
      finSum (fun i=>(C*C)*((s/b i)*(s/b i)))*gap+
      finSum (fun i=>(C*s/(b i*b i))*err i) := by
  have H := abs_sum_of_caps _ _
    (fun i=>inactive_normalized_charge_entry _ _ _ _ _ _ _ (bp i) s0 gap0 (e0 i) C0 (cc i) (rr i))
  rw [AwgnFieldProjection.finSum_add] at H
  have F : (fun i=>(C*C)*((s/b i)*(s/b i))*gap)=(fun i=>gap*((C*C)*((s/b i)*(s/b i)))) := by
    funext i;grind only
  rw [F,AwgnFieldProjection.finSum_scale] at H
  exact le_trans H (by grind only)

/-- Rescale the inactive submatrix by inverse individual site gauges. Its
forcing may share one budget even when the inactive owners are distinct. -/
theorem inactive_owner_subsystem_charge {n : Nat}
    (b rhs coeff : Fin n→R) (E : Fin n→Fin n→R) (T δ : R)
    (bp : ∀ i,0<b i) (hb : ∀ i,b i*realAbs (rhs i)≤T) (δ1 : δ≤1/2)
    (sm : ∀ i,finSum (fun j=>realAbs (E i j)*(1/b j))≤δ*(1/b i))
    (eq : ∀ i,coeff i=rhs i+finSum (fun j=>E i j*coeff j)) :
    ∀ i,b i*realAbs (coeff i)≤2*T := by
  let w := fun i=>1/b i
  have wp i : 0<w i := inverse_positive_of_positive _ (bp i)
  have wb i : w i*b i=1 := div_mul_cancel (by have H:=bp i;grind only)
  have H i : realAbs (rhs i)≤T*w i := by
    apply positive_scale_le_cancel (bp i)
    have H := hb i
    have J := wb i
    grind only
  have B := weighted_row_contraction_solve w rhs coeff E δ T wp H δ1 sm eq
  intro i
  have K := mul_le_mul_of_nonneg_left (B i) (le_of_lt (bp i))
  have J := wb i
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
