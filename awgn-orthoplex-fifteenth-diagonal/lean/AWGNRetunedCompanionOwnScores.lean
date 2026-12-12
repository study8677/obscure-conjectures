import AWGNPhysicalASSharpTransfer
import AWGNHeavyRetunedInverseDensity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt le_trans)

theorem compared_own_profile_budget {m : Nat}
    (α β N : Nat→Fin m→R) (s L : Nat→R)
    (s0 : ∀ t,0≤s t) (L0 : ∀ t,0≤L t)
    (_a0 : ∀ t i,0≤α t i) (b0 : ∀ t i,0≤β t i) (N0 : ∀ t i,0≤N t i)
    (box : ∀ t i,α t i≤2*β t i ∧ β t i≤2*α t i) (own : ∀ t i,N t i≤L t*α t i)
    (rate : RealConverges (fun t=>s t*s t*L t*finSum (fun i=>α t i*N t i)) 0) :
    (∀ t i,N t i≤(2*L t)*β t i) ∧
    RealConverges (fun t=>s t*s t*(2*L t)*finSum (fun i=>β t i*N t i)) 0 := by
  refine ⟨fun t i=>?_,?_⟩
  · have B := mul_le_mul_of_nonneg_left (box t i).1 (L0 t)
    exact le_trans (own t i) (le_trans B (by grind only))
  · have T := dual_scale_const_limit _ 4 rate
    apply nonnegative_squeeze_zero _ _ T
    · intro t
      apply mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (mul_nonneg (by grind only) (L0 t)))
      exact AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (b0 t i) (N0 t i))
    · intro t
      have H := AwgnFieldProjection.finSum_le (fun i=>β t i*N t i) (fun i=>(2:R)*(α t i*N t i))
        (fun i=>by have Z:=mul_le_mul_of_nonneg_right (box t i).2 (N0 t i);grind only)
      rw [AwgnFieldProjection.finSum_scale] at H
      have P := mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (mul_nonneg (show (0:R)≤2 by grind only) (L0 t)))
      grind only

set_option maxHeartbeats 2400000 in
theorem retuned_companion_own_scores {m n d a r : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i))
    (p : Fin r→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (ρ : Fin r→Fin a) (po : ∀ i,o (p i)=A (ρ i))
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α β : Nat→Fin a→R) (L : Nat→R)
    (α0 : ∀ t i,0≤α t i) (β0 : ∀ t j,0≤β t j) (β1 : ∀ t,finSum (β t)=1)
    (L0 : ∀ t,0≤L t)
    (box : ∀ t i,α t i≤2*β t i ∧ β t i≤2*α t i) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (β t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    (∀ t i,N t (A i)≤L t*α t i) →
    RealConverges (fun t=>s t*s t*L t*finSum (fun i=>α t i*N t (A i))) 0 →
    ∃ e k aerr : Nat→R,
      (∀ t,0≤e t) ∧ RealConverges e 0 ∧ (∀ t,0≤k t) ∧ RealConverges k (2*S) ∧
      (∀ t,0≤aerr t) ∧ RealConverges aerr 0 ∧
      (∀ t j,s t*realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t) (U t) j)≤e t*β t (ρ j)) ∧
      (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W t i) (P t))≤k t*s t*(K-dot (U t) (Z t (o i)))) ∧
      ∀ t D,good D→(∀ i,D≠A i)→dot (U t) (Z t D)≤K ∧
        realAbs (dot (U t) (Z t D)-dot (P t) (Z t D))≤aerr t*(K-dot (U t) (Z t D)) := by
  intro N U P own rate
  have fm : PhysicalMixedFrameTail Z W o good s K H Q S G := frame
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own0,same,gc,xc,sm,gs,xs,cap⟩ := frame
  have N0 t i : 0≤N t (A i) := centroid_raw_profile_nonneg _
  obtain ⟨Ndom,Lr⟩ := compared_own_profile_budget α β (fun t i=>N t (A i)) s L s0 L0 α0 β0 N0 box own rate
  obtain ⟨e,k,e0,eL,k0,kL,c,axis,_⟩ := physical_adjusted_own_packet W Z o good s K H Q S G fm
    A ag p pi ρ po hp β β (fun _=>1) (fun t=>2*L t) β0 β1 β0 (fun _=>by grind only)
    (fun t=>mul_nonneg (show (0:R)≤2 by grind only) (L0 t))
    (fun t i=>by have H:=β0 t i;grind only) Ndom Lr
  have C t j : s t*realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t) (U t) j)≤e t*β t (ρ j) := by
    simpa only [Lean.Grind.Semiring.one_mul] using c t j
  let aerr := fun t=>(r:R)*S*e t
  refine ⟨e,k,aerr,e0,eL,k0,kL,fun t=>mul_nonneg (mul_nonneg (nat_real_nonnegative _) S0) (e0 t),
    dual_scale_const_limit _ ((r:R)*S) eL,C,fun t i no=>?_,fun t D dg no=>?_⟩
  · simpa only [Lean.Grind.Semiring.mul_one] using axis t i no
  · exact sharp_merged_exterior_score (fun i=>Z t (A i)) (fun i=>W t (p i)) (Z t D)
      ρ (β t) (projectionCoefficients (fun i=>W t (p i)) (hp t) (U t)) (s t) (e t) S K
      (s0 t) (e0 t) S0 (β0 t) (β1 t) (fun j=>cap t _ _ (ag j) dg (Ne.symm (no j))) (C t)
      (fun j=>by rw [←po j];exact xs t _ _ dg (by rw [po j];exact Ne.symm (no (ρ j))))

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
