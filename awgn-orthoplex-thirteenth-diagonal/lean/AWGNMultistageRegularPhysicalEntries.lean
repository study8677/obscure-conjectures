import AWGNPairRegularVirtualMaskedCore
import AWGNMultistageRegularOwnedKernel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 5900000 in
theorem multistage_regular_physical_entry_limits {n a d : Nat}
    (W : Nat→Fin n→Fin d→R)
    (Z : Nat→Fin a→Fin d→R)
    (o : Fin n→Option (Fin a)) (s : Nat→R)
    (u θ N : Nat→Fin a→R) (Nw : Nat→Fin n→R) (L : Nat→R)
    (H Q G S B K : R) (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (S0 : 0≤S) (B0 : 0≤B)
    (sp : ∀ t,0<s t) (Lp : ∀ t,0<L t)
    (uP : ∀ t i,0<u t i) (θP : ∀ t i,0<θ t i)
    (defn : ∀ t i,θ t i=u t i/L t)
    (n0 : ∀ t i,0≤N t i) (nw0 : ∀ t i,0≤Nw t i)
    (own : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤B)
    (gc : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (xc : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (gs : ∀ t i j u v,o i=some u→o j=some v→u≠v→
      realAbs (axisDefect (W t) i j)≤G*(s t*s t)*(K-dot (Z t u) (Z t v)))
    (xs : ∀ t i j u,o j=some u→u≠i→
      realAbs (dot (W t j) (Z t i))≤S*s t*(K-dot (Z t u) (Z t i)))
    (ss : RealConverges s 0) (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (weighted : ∀ i,RealConverges (fun t=>s t*N t i*θ t i) 0)
    (entry : ∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j))))
    (freer : ∀ i,RealConverges (fun t=>s t*s t*s t*N t i/θ t i) 0) :
    let ρ := mixedOwnerRadius o s θ
    (∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0) ∧
    (∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0) := by
  intro ρ
  have base t i : (1/L t)*u t i=θ t i := by rw [defn];grind only
  have leave (i : Fin a) (X : Nat→R) (C : R) (C0 : 0≤C)
      (Xb : ∀ t,realAbs (X t)≤C*(s t*s t)*N t i) :
      RealConverges (fun t=>realAbs (X t)/(θ t i/s t)) 0 := by
    have limitR := dual_scale_const_limit _ C (freer i)
    apply scaled_bound_limit_zero _ _ limitR
    · intro t
      have A := (dual_positive_quantities_nonzero _ _ (θP t i) (sp t)).2.2.2
      exact frame_div_nonnegative _ _ (realAbs_bounds _).1 A
    · intro t
      have A := (dual_positive_quantities_nonzero _ _ (θP t i) (sp t)).2.2.2
      have I := inverse_positive_of_positive _ A
      have sr := div_mul_cancel (a:=θ t i) (show s t≠0 by have H:=sp t;grind only)
      have rr := div_mul_cancel (a:=1) (show θ t i/s t≠0 by grind only)
      have tr := div_mul_cancel (a:=1) (show θ t i≠0 by have H:=θP t i;grind only)
      have qq : 1/(θ t i/s t)=s t/θ t i := by
        have E : (1/(θ t i/s t))*θ t i=(s t/θ t i)*θ t i := by grind only
        have P := congrArg (fun x:R=>x*(1/θ t i)) E
        grind only
      have H := mul_le_mul_of_nonneg_right (Xb t) (le_of_lt I)
      rw [qq] at H
      grind only
  have kern := multistage_regular_owned_kernel s (fun t=>1/L t) Z N u θ K 1 1 sp
    (fun t=>inverse_positive_of_positive _ (Lp t)) (by grind only) (by grind only) uP θP n0
    (fun t i=>by rw [Lean.Grind.Semiring.one_mul,base];exact AwgnFieldToolkit.le_refl)
    (fun t i=>by rw [Lean.Grind.Semiring.one_mul,base];exact AwgnFieldToolkit.le_refl) shr entry
  exact nested_virtual_weighted_physical_entries W Z o s θ N Nw H Q G S B K
    H0 Q0 G0 S0 B0 sp θP n0 nw0 own free gc xc gs xs ss weighted leave kern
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
