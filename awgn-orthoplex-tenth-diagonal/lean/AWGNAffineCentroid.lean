import AWGNMovingSpan

namespace AwgnCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent codeGram codeGram_matVec matVec dot finSum finSum_succ
  finSum_sub finSum_scale)
local notation "R" => RatCompletion

def affineDifferences {m d : Nat} (V : Fin (m+1)→Fin d→R) : Fin m→Fin d→R :=
  fun i j=>V i.succ j-V 0 j

noncomputable def affineLift {m : Nat} (a : R) (c : Fin m→R) : Fin (m+1)→R :=
  Fin.cases (a+finSum c) (fun i=> -c i)

theorem affine_lift_sum {m : Nat} (a : R) (c : Fin m→R) :
    finSum (affineLift a c)=a := by
  unfold affineLift
  rw [finSum_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  have H := finSum_sub (fun _=>0) c
  simp only [AwgnFieldProjection.finSum_zero] at H
  have E : (fun i=>0-c i)=(fun i=> -c i) := by funext i; grind
  rw [E] at H
  grind

theorem affine_lift_position {m d : Nat} (V : Fin (m+1)→Fin d→R)
    (a : R) (c : Fin m→R) (j : Fin d) :
    coordinates V (affineLift a c) j = a*V 0 j - coordinates (affineDifferences V) c j := by
  unfold coordinates affineLift affineDifferences
  rw [finSum_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  have E : (fun i=>c i*(V i.succ j-V 0 j)) =
        (fun i=>c i*V i.succ j - V 0 j*c i) := by funext i;grind
  rw [E,finSum_sub,finSum_scale]
  have F : (fun i=> -c i*V i.succ j) =
        (fun i=>0 - c i*V i.succ j) := by funext i;grind
  rw [F,finSum_sub,AwgnFieldProjection.finSum_zero]
  grind

theorem affine_differences_independent {m d : Nat} (V : Fin (m+1)→Fin d→R)
    (q : Fin (m+1)→R) (hq : finSum q=1)
    (hnull : ∀ c,(∀ j,coordinates V c j=0) → ∃ a,∀ i,c i=a*q i) :
    CoordinateIndependent (affineDifferences V) := by
  intro c hc i
  have E : ∀ j,coordinates V (affineLift 0 c) j=0 := by
    intro j
    rw [affine_lift_position]
    have H : coordinates (affineDifferences V) c j=0 := hc j
    rw [H]
    grind
  obtain ⟨a,ha⟩ := hnull _ E
  have F : affineLift 0 c=fun (i : Fin (m+1))=>a*q i := funext ha
  have G := affine_lift_sum 0 c
  rw [F,finSum_scale,hq] at G
  have ha0 : a=0 := by grind
  have J := ha i.succ
  change -c i=a*q i.succ at J
  rw [ha0] at J
  grind

noncomputable def movingAffineCentroid {m d : Nat} (V : Nat→Fin (m+1)→Fin d→R) :
    Nat→Fin d→R := movingResidual (fun t=>affineDifferences (V t)) (fun t=>V t 0)

noncomputable def movingAffineWeights {m d : Nat} (V : Nat→Fin (m+1)→Fin d→R)
    (t : Nat) : Fin (m+1)→R :=
  affineLift 1 (movingCoefficients (fun t=>affineDifferences (V t)) (fun t=>V t 0) t)

theorem moving_affine_centroid_weights {m d : Nat} (V : Nat→Fin (m+1)→Fin d→R)
    (t : Nat) :
    finSum (movingAffineWeights V t)=1 ∧
    coordinates (V t) (movingAffineWeights V t)=movingAffineCentroid V t := by
  constructor
  · exact affine_lift_sum _ _
  · funext j
    unfold movingAffineWeights movingAffineCentroid movingResidual movingCoefficients
    rw [affine_lift_position]
    grind

theorem affine_lift_recovers_weights {m : Nat} (q : Fin (m+1)→R) (hq : finSum q=1) :
    affineLift 1 (fun i=> -q i.succ)=q := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · have E : (fun (i : Fin m)=> -q i.succ)=(fun i=>0-q i.succ) := by funext i;grind
    unfold affineLift
    simp only [Fin.cases_zero]
    rw [E,finSum_sub,AwgnFieldProjection.finSum_zero]
    rw [finSum_succ] at hq
    grind
  · unfold affineLift
    simp only [Fin.cases_succ]
    grind

theorem moving_affine_weights_limit {m d : Nat} (V : Nat→Fin (m+1)→Fin d→R)
    (V0 : Fin (m+1)→Fin d→R) (q : Fin (m+1)→R)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hq : finSum q=1) (hq0 : ∀ j,coordinates V0 q j=0)
    (hnull : ∀ c,(∀ j,coordinates V0 c j=0) → ∃ a,∀ i,c i=a*q i) :
    ∀ i,RealConverges (fun t=>movingAffineWeights V t i) (q i) := by
  let W := fun t=>affineDifferences (V t)
  let W0 := affineDifferences V0
  let c := fun (i : Fin m)=> -q i.succ
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) :=
    fun i j=>limit_sub _ _ _ _ (hV i.succ j) (hV 0 j)
  have hind := affine_differences_independent V0 q hq hnull
  have hc : coordinates W0 c=V0 0 := by
    funext j
    have H := affine_lift_position V0 1 c j
    have E : affineLift 1 c=q := affine_lift_recovers_weights q hq
    rw [E,hq0] at H
    change 0=1*V0 0 j-coordinates W0 c j at H
    grind
  have coef := moving_coefficients_limit W W0 (fun t=>V t 0) (V0 0) hind hW (hV 0)
  rw [coefficients_eq_of_representation W0 hind (V0 0) c hc] at coef
  intro i
  have E : affineLift 1 c=q := affine_lift_recovers_weights q hq
  rw [←E]
  refine Fin.cases ?_ (fun i=>?_) i
  · exact limit_add _ _ _ _ (limit_const 1) (limit_finSum _ _ coef)
  · exact limit_neg _ _ (coef i)

theorem moving_affine_centroid_limit {m d : Nat} (V : Nat→Fin (m+1)→Fin d→R)
    (V0 : Fin (m+1)→Fin d→R) (q : Fin (m+1)→R)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hq : ∀ j,coordinates V0 q j=0)
    (hlim : ∀ i,RealConverges (fun t=>movingAffineWeights V t i) (q i)) :
    ∀ j,RealConverges (fun t=>movingAffineCentroid V t j) 0 := by
  intro j
  have H := limit_finSum (fun t i=>movingAffineWeights V t i*V t i j)
    (fun i=>q i*V0 i j) (fun i=>limit_mul _ _ _ _ (hlim i) (hV i j))
  have H' : RealConverges (fun t=>coordinates (V t) (movingAffineWeights V t) j)
      (coordinates V0 q j) := H
  simp only [(moving_affine_centroid_weights V _).2,hq] at H'
  exact H'

theorem moving_affine_weights_eventually_positive {m d : Nat}
    (V : Nat→Fin (m+1)→Fin d→R) (q : Fin (m+1)→R)
    (hq : ∀ i,0<q i)
    (hl : ∀ i,RealConverges (fun t=>movingAffineWeights V t i) (q i)) :
    ∃ N,∀ t,N≤t → ∀ i,0<movingAffineWeights V t i := by
  apply cofinite_all_coordinates
  intro i
  obtain ⟨N,hN⟩ := hl i (q i) (hq i)
  exact ⟨N,fun t ht=>by have H:=hN t ht;grind⟩

theorem moving_affine_centroid_eventually_orthogonal {m d : Nat}
    (V : Nat→Fin (m+1)→Fin d→R) (V0 : Fin (m+1)→Fin d→R)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (h0 : CoordinateIndependent (affineDifferences V0)) :
    ∃ N,∀ t,N≤t → ∀ i,dot (affineDifferences (V t) i) (movingAffineCentroid V t)=0 := by
  let W := fun t=>affineDifferences (V t)
  let G := fun t=>codeGram (W t)
  let G0 := codeGram (affineDifferences V0)
  have hW i j : RealConverges (fun t=>W t i j) (affineDifferences V0 i j) :=
    limit_sub _ _ _ _ (hV i.succ j) (hV 0 j)
  have hG : ∀ i j,RealConverges (fun t=>G t i j) (G0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hW i) (hW j)
  have hk := independent_gram_trivial (affineDifferences V0) h0
  obtain ⟨N,hN⟩ := limit_invertibility_stable G G0 (matrixInverse G0 hk) hG
    (matrix_inverse_left G0 hk)
  refine ⟨N,fun t ht i=>?_⟩
  have H : TrivialKernel (G t) := hN t ht
  unfold movingAffineCentroid movingResidual
  change dot (W t i) (fun j=>V t 0 j-coordinates (W t)
    (matVec (eventualInverse G t) (fun k=>dot (W t k) (V t 0))) j)=0
  rw [AwgnFieldProjection.dot_sub,←codeGram_matVec,eventual_inverse_eq G t H]
  change dot (W t i) (V t 0)-
    matVec (G t) (matVec (matrixInverse (G t) H) (fun k=>dot (W t k) (V t 0))) i=0
  rw [matrix_inverse_right]
  grind

theorem affine_norm_minimal_of_orthogonal {m d : Nat} (W : Fin m→Fin d→R)
    (z : Fin d→R) (hz : ∀ i,dot (W i) z=0) (c : Fin m→R) :
    dot z z≤dot (fun j=>z j+coordinates W c j) (fun j=>z j+coordinates W c j) := by
  open AwgnFieldProjection in
  have Z : dot z (coordinates W c)=0 := by
    rw [dot_coordinates]
    simp only [dot_comm z,hz,AwgnFieldToolkit.mul_zero,finSum_zero]
  rw [AwgnFieldProjection.dot_add_right]
  rw [AwgnFieldProjection.dot_comm (fun j=>z j+coordinates W c j) z,
    AwgnFieldProjection.dot_comm (fun j=>z j+coordinates W c j) (coordinates W c)]
  rw [AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,
    Z,AwgnFieldProjection.dot_comm (coordinates W c) z,Z]
  have H := AwgnFieldProjection.dot_self_nonneg (coordinates W c)
  grind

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
