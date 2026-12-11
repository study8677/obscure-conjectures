import AWGNMergeProjectionBudget
import AWGNVanishingOwnerRowCoupling

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel le_of_lt)

theorem merged_correction_coarse_exterior {n d : Nat}
    (W : Fin n→Fin d→R) (e : Fin d→R) (c N α : Fin n→R)
    (M L F H s : R)
    (h0 : 0≤H) (s0 : 0≤s) (F0 : 0≤F) (_Np : ∀ i,0≤N i)
    (αp : ∀ i,0<α i) (own : ∀ i,N i≤L*α i)
    (coef : ∀ i,realAbs (c i)≤M/α i)
    (gram : ∀ i,realAbs (dot e (W i))≤(H*(s*s))*F*N i) :
    realAbs (dot e (coordinates W c))≤(n:R)*H*(s*s)*F*(M*L) := by
  rw [AwgnFieldProjection.dot_coordinates]
  have point i : realAbs (c i*dot e (W i))≤H*(s*s)*F*(M*L) := by
    have e := abs_product_of_caps _ _ _ _ (coef i) (gram i)
    have P := mul_le_mul_of_nonneg_left (own i) (mul_nonneg (mul_nonneg h0 (mul_nonneg s0 s0)) F0)
    have C : 0≤M/α i := le_trans (realAbs_bounds _).1 (coef i)
    have Q := mul_le_mul_of_nonneg_left P C
    have J := div_mul_cancel (a:=M) (show α i≠0 by have T:=αp i;grind only)
    exact le_trans e (by grind only)
  have K := abs_sum_of_caps _ _ point
  rw [finSum_const_real] at K
  exact le_trans K (by grind only)

theorem projection_rhs_plus_weighted_charge {n d : Nat}
    (W : Fin n→Fin d→R) (hi : CoordinateIndependent W) (Q : Fin d→R)
    (N : Fin n→R) (H s : R) (i : Fin n)
    (G : ∀ j,realAbs (axisDefect W i j)≤(H*(s*s))*N i*N j) :
    realAbs (projectionCoefficients W hi Q i)≤realAbs (dot Q (W i))+
      (H*(s*N i))*finSum (fun j=>(s*N j)*realAbs (projectionCoefficients W hi Q j)) := by
  let c := projectionCoefficients W hi Q
  have h j : realAbs (axisDefect W i j*c j)≤
      (H*(s*N i))*((s*N j)*realAbs (c j)) := by
    have B := abs_product_of_caps _ _ _ _ (G j) (AwgnFieldToolkit.le_refl (a:=realAbs (c j)))
    exact le_trans B (by grind only)
  have K := abs_sum_of_caps _ _ h
  rw [finSum_scale] at K
  have eq : c i=dot Q (W i)+finSum (fun j=>axisDefect W i j*c j) :=
    projection_as_gram_solve W hi Q i
  calc
    realAbs (c i)=realAbs (dot Q (W i)+finSum (fun j=>axisDefect W i j*c j)) := congrArg realAbs eq
    _≤_ := by
      let u := dot Q (W i)
      let v := finSum (fun j=>axisDefect W i j*c j)
      have E := realAbs_bounds u
      have F := realAbs_bounds v
      change realAbs (u+v)≤realAbs u+(H*(s*N i))*finSum (fun j=>(s*N j)*realAbs (c j))
      conv => lhs; unfold realAbs
      split <;> grind only

theorem exterior_finite_row_product_vanishes
    (p c s B C e Rho : Nat→R) (Blim Clim : R)
    (_s0 : ∀ t,0≤s t) (_B0 : ∀ t,0≤B t) (_C0 : ∀ t,0≤C t)
    (sL : RealConverges s 0) (BL : RealConverges B Blim) (CL : RealConverges C Clim)
    (eL : RealConverges e 0) (RL : RealConverges (fun t=>s t*Rho t) 0)
    (bp : ∀ t,realAbs (p t)≤e t+B t*Rho t)
    (bc : ∀ t,realAbs (c t)≤s t*C t) :
    RealConverges (fun t=>p t*c t) 0 := by
  have aL := limit_mul _ _ _ _ (limit_mul _ _ _ _ sL CL) eL
  rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at aL
  have bL := limit_mul _ _ _ _ (limit_mul _ _ _ _ CL BL) RL
  rw [AwgnFieldToolkit.mul_zero] at bL
  have L := limit_add _ _ _ _ aL bL
  rw [AwgnFieldToolkit.zero_add] at L
  apply limit_from_real_abs_zero
  apply nonnegative_squeeze_zero _ _ L
  · intro t
    exact (realAbs_bounds (p t*c t)).1
  · intro t
    have T := abs_product_of_caps _ _ _ _ (bp t) (bc t)
    exact le_trans T (by grind only)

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
