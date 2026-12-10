import AWGNStableSecondBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem second_adjustment_is_relative_little_o
    (w D a x : Nat→R)
    (buf : ∃ N,∀ t,N≤t→1≤w t*D t*a t)
    (xl : RealConverges (fun t=>w t*D t*x t) 0) :
    RealConverges (fun t=>x t/a t) 0 := by
  obtain ⟨N,H⟩ := buf
  intro ε ep
  obtain ⟨I,K⟩ := xl ε ep
  refine ⟨N+I,fun t ht=>?_⟩
  have Ht := H t (by omega)
  have X := K t (by omega)
  have an : a t≠0 := by
    intro Z
    rw [Z,AwgnFieldToolkit.mul_zero] at Ht
    grind only
  have Eq : (x t/a t)*a t=x t := AwgnFieldToolkit.div_mul_cancel an
  have Co : (x t/a t)*(w t*D t*a t)=w t*D t*x t := by grind only
  constructor
  · by_cases U : x t/a t-0<ε
    · exact U
    · have P := mul_le_mul_of_nonneg_right (show ε≤x t/a t by grind only)
        (show 0≤w t*D t*a t by grind only)
      have Q := mul_le_mul_of_nonneg_left Ht (AwgnFieldToolkit.le_of_lt ep)
      rw [Co] at P
      grind only
  · by_cases U : 0-x t/a t<ε
    · exact U
    · have P := mul_le_mul_of_nonneg_right (show ε≤ -(x t/a t) by grind only)
        (show 0≤w t*D t*a t by grind only)
      have Q := mul_le_mul_of_nonneg_left Ht (AwgnFieldToolkit.le_of_lt ep)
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
