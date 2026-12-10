import AWGNPhysicalOwnedProjection

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The grouped finite error factors into four dimensionless quantities.
The constants in the mixed-site and Gram estimates need not coincide. -/
theorem owned_projection_budget_factorization (S G H s P Q A B SB SF gap : R) :
    ((S*s)*(P*s))*A*gap+
        2*(Q*s)*(((S*s)+(G*(s*s)*(P*s))*A)*B*gap+(H*(s*s)*(P*s)*SF)*SB)+
        (P*s)*(Q*s)*SF =
      (S*(s*s*P*A)+2*(s*s*Q*B)*(S+G*(s*s*P*A)))*gap+
        (s*s*P*Q*SF)*(1+2*(H*(s*s)*SB)) := by
  grind only

theorem owned_projection_limit_envelope
    (A B Rb Fb : Nat→R) (S G : R)
    (ha : RealConverges A 0) (hb : RealConverges B 0)
    (hr : RealConverges Rb 0) (hf : RealConverges Fb 0) :
    RealConverges (fun t=>S*A t+2*B t*(S+G*A t)) 0 ∧
      RealConverges (fun t=>Fb t*(1+2*Rb t)) 0 := by
  have ha' := limit_mul _ _ _ _ (limit_const S) ha
  rw [AwgnFieldToolkit.mul_zero] at ha'
  have hg' := limit_mul _ _ _ _ (limit_const G) ha
  rw [AwgnFieldToolkit.mul_zero] at hg'
  have hga := limit_add _ _ _ _ (limit_const S) hg'
  rw [AwgnFieldToolkit.add_zero] at hga
  have hb' := limit_mul _ _ _ _ (limit_const (2:R)) hb
  rw [AwgnFieldToolkit.mul_zero] at hb'
  have H := limit_mul _ _ _ _ hb' hga
  rw [AwgnFieldToolkit.zero_mul] at H
  have Ra := limit_add _ _ _ _ ha' H
  rw [AwgnFieldToolkit.zero_add] at Ra
  have hr' := limit_mul _ _ _ _ (limit_const (2:R)) hr
  rw [AwgnFieldToolkit.mul_zero] at hr'
  have H := limit_add _ _ _ _ (limit_const (1:R)) hr'
  rw [AwgnFieldToolkit.add_zero] at H
  have Rf := limit_mul _ _ _ _ hf H
  rw [AwgnFieldToolkit.zero_mul] at Rf
  exact ⟨Ra,Rf⟩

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
