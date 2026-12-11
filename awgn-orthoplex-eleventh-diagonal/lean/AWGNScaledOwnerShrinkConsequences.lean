import AWGNScaledCentroidReceiverAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left div_mul_cancel)

theorem normal_owner_mean_controls_majorant {k : Nat}
    (s L : Nat→R) (a N : Nat→Fin k→R) (s0 : ∀ t,0≤s t)
    (a0 : ∀ t i,0≤a t i) (am : ∀ t,finSum (a t)=1)
    (n1 : ∀ t i,1≤N t i) (L0 : ∀ t,0≤L t)
    (Lsmall : RealConverges (fun t=>s t*s t*L t*finSum (fun i=>a t i*N t i)) 0) :
    RealConverges (fun t=>s t*s t*L t) 0 := by
  apply scaled_bound_limit_zero _ _ Lsmall
  · intro t
    have H : 0≤s t*s t := mul_nonneg (s0 t) (s0 t)
    exact mul_nonneg H (L0 t)
  · intro t
    have H : 0≤s t*s t := mul_nonneg (s0 t) (s0 t)
    have P := finSum_le (a t) (fun i=>a t i*N t i) (fun i=>by
      have A := mul_le_mul_of_nonneg_left (n1 t i) (a0 t i)
      rwa [Lean.Grind.Semiring.mul_one] at A)
    rw [am] at P
    have G := mul_le_mul_of_nonneg_left P (mul_nonneg H (L0 t))
    rwa [Lean.Grind.Semiring.mul_one] at G

theorem normal_owner_rate_above_convex_atom
    (s w a : Nat→R) (wp : ∀ t,0<w t) (ap : ∀ t,0<a t) (ale : ∀ t,a t≤1)
    (L : RealConverges (fun t=>s t/(w t*a t)) 0) :
    RealConverges (fun t=>s t/w t) 0 := by
  have Ez (t : Nat) : s t/(w t*a t)*a t=s t/w t := by
    have A := div_mul_cancel (a:=s t)
      (show w t*a t≠0 by have H:=AwgnFieldToolkit.mul_pos (wp t) (ap t);grind only)
    have B := div_mul_cancel (a:=s t) (show w t≠0 by have H:=wp t;grind only)
    have C := div_mul_cancel (a:=1) (show w t≠0 by have H:=wp t;grind only)
    have E : (s t/(w t*a t)*a t-s t/w t)*w t=0 := by grind only
    have G := congrArg (fun x:R=>x*(1/w t)) E
    grind only
  intro ε ep
  obtain ⟨J,H⟩ := L ε ep
  refine ⟨J,fun t ht=>?_⟩
  have M := H t ht
  have Q := real_mul_cap (s t/(w t*a t)) (a t) ε 1
    (by constructor <;> grind only) (by have G:=ap t;have U:=ale t;constructor <;> grind only)
  have P := ap t
  have D := ale t
  have G₁ := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show s t/(w t*a t)<ε by grind only) P
  have G₂ := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show -ε<s t/(w t*a t) by grind only) P
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left D (le_of_lt ep)
  change (s t/w t)-0<ε ∧ 0-(s t/w t)<ε
  rw [←Ez]
  exact ⟨by grind only,by grind only⟩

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
