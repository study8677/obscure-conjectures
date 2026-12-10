import AWGNSharpMergedExteriorTail
import AWGNPhysicalScaledOwnRowCharge
import AWGNPhysicalFreeOwnerCharge
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 3400000 in
theorem physical_adjusted_own_packet {m n d a r : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i))
    (p : Fin r→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (ρ : Fin r→Fin a) (po : ∀ i,o (p i)=A (ρ i))
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α θ : Nat→Fin a→R) (lam L : Nat→R)
    (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1) (θ0 : ∀ t i,0≤θ t i)
    (l0 : ∀ t,0≤lam t) (L0 : ∀ t,0≤L t) (dom : ∀ t i,θ t i≤2*lam t*α t i) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let V := fun t=>coordinates (fun i=>Z t (A i)) (θ t)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (V t)
    (∀ t i,N t (A i)≤L t*α t i) →
    RealConverges (fun t=>s t*s t*L t*PA t) 0 →
    ∃ e k : Nat→R,
      (∀ t,0≤e t) ∧ RealConverges e 0 ∧ (∀ t,0≤k t) ∧ RealConverges k (2*S) ∧
      (∀ t j,s t*realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t) (V t) j)≤e t*(lam t*α t (ρ j))) ∧
      (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W t i) (P t))≤k t*lam t*s t*(K-dot (U t) (Z t (o i)))) ∧
      (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W t i) (P t))≤4*Q*(s t*PA t)*(lam t*N t (o i))) := by
  intro N PA V U P NA rate
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  let f := fun t=>s t*s t*L t*PA t
  let e := fun t=>4*Q*f t
  let k := fun t=>2*S+4*Q*G*(r:R)*f t
  have PA0 t : 0≤PA t := AwgnFieldProjection.finSum_nonneg _ (fun i=>
    mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))
  have f0 t : 0≤f t := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t)) (PA0 t)
  have q4 : 0≤4*Q := mul_nonneg (by grind only) Q0
  have kPart t : 0≤4*Q*G*(r:R)*f t :=
    mul_nonneg (mul_nonneg (mul_nonneg q4 G0) (nat_real_nonnegative _)) (f0 t)
  have kL : RealConverges k (2*S) := by
    have F := limit_add _ _ _ _ (limit_const (2*S)) (dual_scale_const_limit _ (4*Q*G*(r:R)) rate)
    simpa only [AwgnFieldToolkit.add_zero] using F
  have l2 t : 0≤2*lam t := mul_nonneg (by grind only) (l0 t)
  have D t j : θ t j≤(2*lam t)*α t j := dom t j
  refine ⟨e,k,fun t=>mul_nonneg q4 (f0 t),dual_scale_const_limit _ (4*Q) rate,
    fun t=>by have T:=kPart t;dsimp [k];grind only,kL,fun t j=>?_,fun t i ne=>?_,fun t i ne=>?_⟩
  · have F := physical_dominated_own_projection_coefficients (W t) (Z t) o p pi (hp t)
      A (α t) (θ t) (s t) H Q (2*lam t) (s0 t) H0 Q0 (l2 t) (θ0 t) (D t) (gc t) (fun i=>xc t _ (ag i)) (sm t) j
    change realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t) (V t) j)≤
      ((2*lam t)*s t*(2*(Q*PA t)))*N t (o (p j)) at F
    rw [po] at F
    have B := mul_le_mul_of_nonneg_left F (s0 t)
    have Lr := mul_le_mul_of_nonneg_left (NA t (ρ j))
      (mul_nonneg (mul_nonneg (mul_nonneg (l2 t) (s0 t)) (mul_nonneg (show (0:R)≤2 by grind only) (mul_nonneg Q0 (PA0 t)))) (s0 t))
    apply le_trans B
    dsimp [e,f]
    calc
      _=((2*lam t)*s t*(2*(Q*PA t))*s t)*N t (A (ρ j)) := by grind only
      _≤_ := Lr
      _=_ := by grind only
  · have bound := physical_scaled_own_row_charge (W t) (Z t) o p pi (hp t) A ρ po good og ag
      (α t) (θ t) K (s t) H Q S G (2*lam t) (L t)
      (s0 t) H0 Q0 S0 G0 (l2 t) (L0 t) (α0 t) (α1 t) (θ0 t) (D t) (NA t) (gc t)
      (fun i=>xc t _ (ag i)) (sm t) (gs t) (xs t)
      (fun B bg no j=>cap t _ _ (ag j) bg (Ne.symm (no j)))
    have F := bound.2 i ne
    change realAbs (dot (W t i) (P t))≤
      ((2*lam t)*s t*(S+(G*s t*s t*(2*(Q*PA t))*L t*(r:R))))*(K-dot (U t) (Z t (o i))) at F
    apply le_trans F
    dsimp [k,f]
    grind only
  · have nd j : i≠p j := fun h=>ne (ρ j) (by rw [h,po])
    have F := physical_free_owner_charge (W t) (hW t) (Z t) o p pi (hp t) A (α t) (θ t)
      i nd (s t) H Q (2*lam t) (s0 t) H0 Q0 (l2 t) (α0 t) (θ0 t)
      (D t) (gc t) (fun i=>xc t _ (ag i)) (sm t)
    change realAbs (dot (W t i) (P t))≤2*((2*lam t)*Q*s t*PA t)*N t (o i) at F
    exact le_trans F (by grind only)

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
