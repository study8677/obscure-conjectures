import AWGNPairRegularFullSupportFreeRoom
import AWGNMaskedWeightedCoefficientBridge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_le CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 4200000 in
theorem pair_regular_masked_normalization {b : Nat}
    (α α' : Fin 2→R) (β v : Fin b→R)
    (a1 : finSum α=1) (ap : ∀ i,0<α' i) (β0 : ∀ i,0≤β i) (vp : ∀ i,0<v i)
    (βle : ∀ i,β i≤v i) (lo : ∀ i,α i≤2*α' i) (hi : ∀ i,α' i≤2*α i) :
    let raw := pairRegularSites α' β
    let ref := pairRegularSites α' v
    let N := finSum raw
    let M := 1+finSum v
    let θ := fun i=>ref i/N
    let η := fun i=>raw i/N
    0<N ∧ (1/2:R)≤N ∧ N≤2*M ∧ 0<M ∧
    (∀ i,0<ref i) ∧ (∀ i,0<θ i) ∧ (∀ i,0≤η i) ∧ (∀ i,η i≤θ i) ∧ finSum η=1 := by
  intro raw ref N M θ η
  have eq : N=finSum α'+finSum β := by
    change finSum raw=_
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=b)]
    change finSum (fun i=>raw (pairRegularA i))+finSum (fun i=>raw (pairRegularB i))=_
    simp only [raw,pairRegular_A,pairRegular_B]
  have P := finSum_le α (fun i=>2*α' i) lo
  have Q := finSum_le α' (fun i=>2*α i) hi
  rw [AwgnFieldProjection.finSum_scale,a1] at P Q
  have βN := AwgnFieldProjection.finSum_nonneg _ β0
  have vN := AwgnFieldProjection.finSum_nonneg v (fun i=>le_of_lt (vp i))
  have W := finSum_le β v βle
  have Np : 0<N := by grind only
  have Nlo : (1/2:R)≤N := by grind only
  have Nhi : N≤2*M := by dsimp [M];grind only
  have mp : 0<M := by dsimp [M];grind only
  have pp : ∀ i,0<ref i := by
    refine Fin.addCases (motive:=fun i=>0<ref i) ?_ ?_
    · intro i;change 0<ref (pairRegularA i);simpa only [ref,pairRegular_A] using ap i
    · intro i;change 0<ref (pairRegularB i);simpa only [ref,pairRegular_B] using vp i
  have βN' : ∀ i,0≤raw i ∧ raw i≤ref i := by
    refine Fin.addCases (motive:=fun i=>0≤raw i ∧ raw i≤ref i) ?_ ?_
    · intro i;change 0≤raw (pairRegularA i) ∧ raw (pairRegularA i)≤ref (pairRegularA i)
      simp only [raw,ref,pairRegular_A]
      exact ⟨le_of_lt (ap i),AwgnFieldToolkit.le_refl⟩
    · intro i;change 0≤raw (pairRegularB i) ∧ raw (pairRegularB i)≤ref (pairRegularB i)
      simpa only [raw,ref,pairRegular_B] using And.intro (β0 i) (βle i)
  have inv := inverse_positive_of_positive _ Np
  have ηeq : η=(fun i=>(1/N)*raw i) := by funext i;dsimp [η];grind only
  refine ⟨Np,Nlo,Nhi,mp,pp,(fun i=>(dual_positive_quantities_nonzero _ _ (pp i) Np).2.2.2),
    ?_,?_,?_⟩
  · intro i
    rw [ηeq]
    exact mul_nonneg (le_of_lt inv) (βN' i).1
  · intro i
    rw [ηeq]
    have H:=mul_le_mul_of_nonneg_left (βN' i).2 (le_of_lt inv)
    dsimp only [θ]
    grind only
  · rw [ηeq,AwgnFieldProjection.finSum_scale]
    exact div_mul_cancel (show N≠0 by grind only)

set_option maxHeartbeats 1900000 in
theorem pair_regular_virtual_weighted_profile_limit
    (s N u y : Nat→R) (s0 : ∀ t,0≤s t) (N0 : ∀ t,0≤N t) (u0 : ∀ t,0≤u t)
    (yp : ∀ t,0<y t) (yl : ∀ t,(1/2:R)≤y t)
    (sh : RealConverges (fun t=>s t*N t*u t) 0) :
    RealConverges (fun t=>s t*N t*(u t/y t)) 0 := by
  have L := dual_scale_const_limit _ 2 sh
  apply scaled_bound_limit_zero _ _ L
  · intro t
    exact mul_nonneg (mul_nonneg (s0 t) (N0 t)) (frame_div_nonnegative _ _ (u0 t) (yp t))
  · intro t
    have T := div_mul_cancel (a:=u t) (show y t≠0 by have H:=yp t;grind only)
    have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (yl t)
      (mul_nonneg (show (0:R)≤2 by grind only) (mul_nonneg (mul_nonneg (s0 t) (N0 t)) (u0 t)))
    apply positive_scale_le_cancel (yp t)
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
