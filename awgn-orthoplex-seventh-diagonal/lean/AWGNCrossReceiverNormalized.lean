import AWGNPhysicalReceiverBudget
import AWGNFourRayAmplitudeLimits

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The recipient bound with the only dimensional factor kept explicit. -/
theorem receiver_budget_dimensionless (U W K E C s P Q LA LB SB SF H J : R)
    (hs : 0≤s) (hP : 0≤P) (hHJ : H≤J*Q)
    (hrow : 0≤2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB))
    (hf : 0≤SF)
    (err : realAbs (U-W)≤P*s*s*LA*(K-U) +
      H*s*(2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB))+P*H*s*s*SF) :
    let a := P*s*s*LA
    let b := Q*s*s*LB
    let r := C*s*s*SB
    let f := P*Q*s*s*SF
    realAbs (U-W)≤a*(K-U)+J*(2*((1+a)*b*E+r*f)+f) := by
  intro a b r f
  have srow := AwgnFieldToolkit.mul_nonneg hs hrow
  have H1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hHJ srow
  have Psf := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hP hs) hs) hf
  have H2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hHJ Psf
  have hsum : (J*Q)*(s*(2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB))) =
      J*(2*((1+a)*b*E+r*f)) := by
    dsimp [a,b,r,f]
    grind
  have hfin : (J*Q)*(P*s*s*SF)=J*f := by dsimp [f];grind
  rw [hsum] at H1
  rw [hfin] at H2
  dsimp [a]
  grind

theorem normalized_receiver_weighted_transfer (U W K A B E v : R)
    (hv : 0≤v) (hv1 : v≤1)
    (hU : U≤K) (hE : v*(K-U)≤E)
    (err : realAbs (v*(U-W))≤A*E+B) :
    realAbs (v*W)≤realAbs K+E+A*E+B := by
  have G := realAbs_bounds (v*(U-W))
  have H := realAbs_bounds K
  have e2 := AwgnFieldToolkit.le_trans G.2.2 err
  have Ub := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hU hv
  have Kb := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H.2.2 hv
  have Kl := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H.2.1 hv
  have lr := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hv1 H.1
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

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
