import AWGNPhysicalASFiniteOuterProducts

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 3500000 in
theorem physical_companion_outside_products {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (h0 : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (P Bpre Braw : Nat→Fin d→R)
    (B0 : CentroidBlock m) (B0g : good B0) (u : Nat→R) (u0 : ∀ t,0≤u t)
    (F : Fin k→CentroidBlock m) (fg : ∀ j,good (F j))
    (C : Fin k→R) (C0 : ∀ j,0≤C j)
    (kB bB : Nat→R) (kLim : R)
    (kB0 : ∀ t,0≤kB t) (kBL : RealConverges kB kLim)
    (bB0 : ∀ t,0≤bB t) (bBL : RealConverges bB 0)
    (BpreL : ∀ j,RealConverges (fun t=>Bpre t j) 0)
    (live : Fin n→Prop) (isB : Fin n→Bool)
    (part : ∀ i,isB i=false→live i ∨ ∀ t,dot (P t) (W t i)=0)
    (mag : Fin n→R) (mag0 : ∀ i,live i→0≤mag i)
    (lim : Fin n→Fin d→R) (limZ : ∀ i,live i→∀ j,RealConverges (fun t=>Z t (o i) j) (lim i j)) :
    let hw := frame.2.2.2.2.2.2.2.1
    let N := fun t D=>centroidRawProfile (Z t D)
    let R0 := fun t j=>u t*Z t B0 j
    let Fv := fun t i=>Z t (F i)
    (∀ t,u t*N t B0≤1) →
    (∀ t j,N t (F j)≤C j) →
    (∀ t i,live i→N t (o i)≤mag i) →
    (∀ t i,live i→dot (Braw t) (Z t (o i))≤K ∧
      realAbs (dot (Braw t) (Z t (o i))-dot (Bpre t) (Z t (o i)))≤bB t*(K-dot (Braw t) (Z t (o i)))) →
    (∀ t i,live i→realAbs (dot (W t i) (Bpre t))≤kB t*s t*(K-dot (Braw t) (Z t (o i)))) →
    (∀ i,live i→∀ v a : Nat→R,∀ A : R,
      (∀ t,0≤a t)→RealConverges a A→(∀ t,realAbs (v t)≤s t*a t)→
         RealConverges (fun t=>dot (P t) (W t i)*v t) 0) →
    (∀ i,isB i=false→RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (Bpre t) i) 0) ∧
    (∀ i,isB i=false→RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (R0 t) i) 0) ∧
    ∀ i,isB i=false→∀ j,RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (Fv t j) i) 0 := by
  intro hw N R0 Fv uN FN finite BF axis fin
  have fr : PhysicalMixedFrameTail Z W o good s K H Q S G := frame
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  have bn0 t i : 0≤N t (o i) := centroid_raw_profile_nonneg _
  have zero (i : Fin n) (h : ∀ t,dot (P t) (W t i)=0) (X : Nat→Fin d→R) :
      RealConverges (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (X t) i) 0 := by
    have E : (fun t=>dot (P t) (W t i)*projectionCoefficients (W t) (hw t) (X t) i)=(fun _=>0) := by
      funext t;rw [h,AwgnFieldToolkit.zero_mul]
    rw [E]
    exact limit_const 0
  refine ⟨fun i ib=>?_,fun i ib=>?_,fun i ib j=>?_⟩
  · rcases part i ib with ok|z
    · have rel := zero_additive_relative_score_tail (fun t=>dot (Braw t) (Z t (o i)))
        (fun t=>dot (Bpre t) (Z t (o i))) bB K bB0 bBL (fun t=>BF t i ok)
      obtain ⟨_,A,A0,AL,cap⟩ := vanishing_companion_finite_axis_coefficient W W0 Bpre (fun t=>Z t (o i)) (lim i)
        hw h0 WL BpreL (limZ i ok) s (fun t j=>N t (o j)) H K s0 H0 bn0
        (fun j=>shr _ (og j)) gc i (mag i) (fun t=>finite t i ok) _ kB kLim rel kB0 kBL
        (fun t=>axis t i ok)
      exact fin i ok _ A _ A0 AL cap
    · exact zero i z Bpre
  · rcases part i ib with ok|z
    · let b := 2*Q*mag i
      have b0 : 0≤b := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) (mag0 i ok)
      refine fin i ok _ (fun _=>b) b (fun _=>b0) (limit_const _) (fun t=>?_ )
      have T := normalized_external_receiver_row_budget W Z o good s K H Q S G fr B0 B0g u 1 u0 (by grind only) uN t i
      have M := mul_le_mul_of_nonneg_left (finite t i ok) (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) (s0 t))
      apply le_trans T
      dsimp [b]
      grind only
    · exact zero i z R0
  · rcases part i ib with ok|z
    · let b := (2*Q*C j)*mag i
      have b0 : 0≤b := mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) (C0 j)) (mag0 i ok)
      refine fin i ok _ (fun _=>b) b (fun _=>b0) (limit_const _) (fun t=>?_ )
      have T := normalized_external_receiver_row_budget W Z o good s K H Q S G fr (F j) (fg j) (fun _=>1) (C j)
        (fun _=>by grind only) (C0 j) (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using FN t j) t i
      simp only [Lean.Grind.Semiring.one_mul] at T
      have M := mul_le_mul_of_nonneg_left (finite t i ok) (mul_nonneg (mul_nonneg
        (mul_nonneg (show (0:R)≤2 by grind only) Q0) (C0 j)) (s0 t))
      apply le_trans T
      dsimp [b]
      grind only
    · exact zero i z (fun t=>Fv t j)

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
