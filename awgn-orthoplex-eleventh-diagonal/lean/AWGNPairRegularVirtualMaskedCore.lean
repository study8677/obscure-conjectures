import AWGNInactiveRegularVirtualProfile
import AWGNPairRegularFullSupportRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

set_option maxHeartbeats 5900000 in
theorem pair_regular_virtual_masked_coefficient_core {n k d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin (2+k)→Fin d→R)
    (o : Fin n→Option (Fin (2+k))) (s : Nat→R)
    (u η θ N : Nat→Fin (2+k)→R) (Nw : Nat→Fin n→R) (L M : Nat→R)
    (H Q G S B K : R) (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (S0 : 0≤S) (B0 : 0≤B)
    (sp : ∀ t,0<s t) (Lp : ∀ t,0<L t) (Mp : ∀ t,0<M t)
    (uP : ∀ t i,0<u t i) (η0 : ∀ t i,0≤η t i) (θP : ∀ t i,0<θ t i)
    (le : ∀ t i,η t i≤θ t i) (defn : ∀ t i,θ t i=u t i/L t)
    (lM : ∀ t,L t≤2*M t)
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
    (coA : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (pairRegularA i)) (fun t=>u t (pairRegularA j))
      (fun t=>N t (pairRegularA i)) (fun t=>N t (pairRegularA j)))
    (sh : ∀ i j,pairRegularGroup i≠pairRegularGroup j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j)))
    (fr : ∀ i,NestedFreeAtomRoom s M (fun t=>u t i) (fun t=>N t i)) :
    let ρ := mixedOwnerRadius o s θ
    let U := fun t=>coordinates (Z t) (η t)
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hw (t+J)) (U (t+J)) i)≤e t*ρ (t+J) i := by
  intro ρ U
  have base t i : (1/L t)*u t i=θ t i := by rw [defn];grind only
  have leave (i : Fin (2+k)) (X : Nat→R) (C : R) (C0 : 0≤C)
      (Xb : ∀ t,realAbs (X t)≤C*(s t*s t)*N t i) :
      RealConverges (fun t=>realAbs (X t)/(θ t i/s t)) 0 := by
    obtain ⟨v,α,P,vp,αp,P0,cmp,nL,sm,room⟩ := (fr i).bounds
    have rb t : v t*α t≤2*(2*M t)*θ t i := by
      have T := div_mul_cancel (a:=u t i) (show L t≠0 by have h:=Lp t;grind only)
      rw [←defn] at T
      have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (lM t) (le_of_lt (θP t i))
      have X := AwgnFieldToolkit.mul_le_mul_of_nonneg_left G (show (0:R)≤2 by grind only)
      have A := cmp t
      grind only
    have Tc := dual_scale_const_limit _ 2 room
    have E t : 2*(s t*M t/v t)=s t*(2*M t)/v t := by grind only
    exact nested_free_owned_ratio_vanish s (fun t=>2*M t) v α P (fun t=>N t i) X (fun t=>θ t i) C
      sp (fun t=>mul_pos (by grind only) (Mp t)) vp αp (fun t=>θP t i) P0 C0 rb nL Xb sm
      (by simpa only [E] using Tc)
  have kern := pair_regular_owned_kernel s (fun t=>1/L t) Z N u θ K 1 1 sp
    (fun t=>inverse_positive_of_positive _ (Lp t)) (by grind only) (by grind only) uP θP n0
    (fun t i=>by rw [Lean.Grind.Semiring.one_mul,base];exact AwgnFieldToolkit.le_refl)
    (fun t i=>by rw [Lean.Grind.Semiring.one_mul,base];exact AwgnFieldToolkit.le_refl) shr coA sh
  have E := nested_virtual_weighted_physical_entries W Z o s θ N Nw H Q G S B K
    H0 Q0 G0 S0 B0 sp θP n0 nw0 own free gc xc gs xs ss weighted leave kern
  exact masked_owner_coefficients_from_virtual_entries W hw Z o s θ η sp θP η0 le E.1 E.2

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
