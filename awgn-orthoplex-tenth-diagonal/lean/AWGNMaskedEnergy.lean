import AWGNFiniteEnergyEmbedding

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_le finSum_zero finSum_nonneg finSum_add finSum_scale dot)
local notation "R" => RatCompletion

theorem masked_sum_add {n r : Nat} (g : Fin n→Fin r) (x y : Fin n→Fin n→R) :
    distinctBucketTotal g (fun i j=>x i j+y i j)=distinctBucketTotal g x+distinctBucketTotal g y := by
  unfold distinctBucketTotal
  rw [←finSum_add]
  congr
  funext i
  rw [←finSum_add]
  congr
  funext j
  by_cases H : g i=g j <;> simp [H] <;> grind

theorem masked_sum_scale {n r : Nat} (g : Fin n→Fin r) (x : Fin n→Fin n→R) (a : R) :
    distinctBucketTotal g (fun i j=>a*x i j)=a*distinctBucketTotal g x := by
  unfold distinctBucketTotal
  rw [←finSum_scale]
  congr
  funext i
  rw [←finSum_scale]
  congr
  funext j
  by_cases H : g i=g j <;> simp [H,AwgnFieldToolkit.mul_zero]

theorem masked_sum_mono {n r : Nat} (g : Fin n→Fin r) (x y : Fin n→Fin n→R)
    (h : ∀ i j,g i≠g j→x i j≤y i j) :
    distinctBucketTotal g x≤distinctBucketTotal g y := by
  unfold distinctBucketTotal
  apply finSum_le
  intro i
  apply finSum_le
  intro j
  by_cases H : g i=g j
  · simp [H]
  · simpa [H] using h i j H

theorem masked_tangent_energy {n r : Nat} (g : Fin n→Fin r)
    (w z v : Fin n→Fin n→R) (cap E : R) (hc : 0≤cap)
    (ht : ∀ i j,g i≠g j→0≤w i j ∧ w i j≤cap ∧ 0≤v i j ∧ 1+z i j≤v i j)
    (hE : distinctBucketTotal g v≤E) :
    distinctBucketTotal g w+distinctBucketTotal g (fun i j=>w i j*z i j)≤cap*E := by
  rw [←masked_sum_add]
  have H := masked_sum_mono g (fun i j=>w i j+w i j*z i j) (fun i j=>cap*v i j)
    (fun i j h=>by
      obtain ⟨a,b,c,d⟩ := ht i j h
      have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_left d a
      have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_right b c
      grind)
  rw [masked_sum_scale] at H
  exact AwgnFieldToolkit.le_trans H (AwgnFieldToolkit.mul_le_mul_of_nonneg_left hE hc)

theorem eventual_masked_tangent_bound {n r : Nat} (g : Fin n→Fin r)
    (w z v : Nat→Fin n→Fin n→R) (E : Nat→R) (M c K : R)
    (hm : 0<M) (hc : 0≤c) (hK : 0<K) (hmK : c*K=M)
    (hE : ∀ t,0≤E t)
    (hmL : RealConverges (fun t=>distinctBucketTotal g (w t)) M)
    (hcap : ∀ i j,g i≠g j→∃ p,RealConverges (fun t=>w t i j) p ∧ p≤c)
    (ht : ∃ N,∀ t,N≤t→∀ i j,g i≠g j→0≤w t i j ∧ 0≤v t i j ∧ 1+z t i j≤v t i j)
    (hs : EventuallyAboveSmall (fun t=>distinctBucketTotal g (fun i j=>w t i j*z t i j)))
    (hu : ∀ t,distinctBucketTotal g (v t)≤E t) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→K-ε≤E t := by
  intro ε hε
  let Δ : R := M*ε/(4*K+2*ε)
  have hp := AwgnFieldToolkit.mul_pos hm hε
  have hden : 0<4*K+2*ε := by grind
  have hΔeq : Δ*(4*K+2*ε)=M*ε := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hΔ : 0<Δ := by
    by_cases H : 0<Δ
    · exact H
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show Δ≤0 by grind)
      (AwgnFieldToolkit.le_of_lt hden)
    rw [hΔeq,AwgnFieldToolkit.zero_mul] at T
    grind
  let δ : R := Δ/K
  have hδeq : δ*K=Δ := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hδ : 0<δ := by
    by_cases H : 0<δ
    · exact H
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show δ≤0 by grind)
      (AwgnFieldToolkit.le_of_lt hK)
    rw [hδeq,AwgnFieldToolkit.zero_mul] at T
    grind
  have U : ∃ N,∀ t,N≤t→∀ i j,g i≠g j→w t i j≤c+δ := by
    apply cofinite_all_coordinates
    intro i
    apply cofinite_all_coordinates
    intro j
    by_cases H : g i=g j
    · exact ⟨0,fun _ _ notH=>False.elim (notH H)⟩
    · obtain ⟨p,hp,hpc⟩ := hcap i j H
      obtain ⟨N,J⟩ := hp δ hδ
      exact ⟨N,fun t ht _=>by have T:=J t ht;grind⟩
  obtain ⟨A,hA⟩ := U
  obtain ⟨B,hB⟩ := hmL Δ hΔ
  obtain ⟨C,hC⟩ := hs Δ hΔ
  obtain ⟨D,hD⟩ := ht
  refine ⟨A+B+C+D,fun t ht=>?_⟩
  have T := masked_tangent_energy g (w t) (z t) (v t) (c+δ) (E t) (by grind)
    (fun i j h=>by
      obtain ⟨a,b,c'⟩ := hD t (by omega) i j h
      exact ⟨a,hA t (by omega) i j h,b,c'⟩) (hu t)
  have B' := hB t (by omega)
  have C' := hC t (by omega)
  have E0 := hE t
  by_cases Hz : K-ε≤E t
  · exact Hz
  exfalso
  have U' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show E t≤K-ε by grind)
    (show 0≤c+δ by grind)
  have V := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
    (show M-2*Δ≤(c+δ)*(K-ε) by grind) (AwgnFieldToolkit.le_of_lt hK)
  have Ve : K*((c+δ)*(K-ε))=(M+Δ)*(K-ε) := by
    calc
      _ = (c*K+δ*K)*(K-ε) := by grind
      _ = _ := by rw [hmK,hδeq]
  rw [Ve] at V
  have contradiction (M K ε Δ : R) (hE : Δ*(4*K+2*ε)=M*ε)
      (hU : K*(M-2*Δ)≤(M+Δ)*(K-ε))
      (h1 : 0<Δ*K) (h2 : 0≤Δ*ε) : False := by grind
  exact contradiction M K ε Δ hΔeq V (AwgnFieldToolkit.mul_pos hΔ hK)
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hΔ) (AwgnFieldToolkit.le_of_lt hε))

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
