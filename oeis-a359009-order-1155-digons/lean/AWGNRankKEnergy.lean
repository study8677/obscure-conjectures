import AWGNMaskedEnergy

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_nonneg dot)
local notation "R" => RatCompletion

theorem masked_weighted_error_transfer {n r : Nat} (g : Fin n→Fin r)
    (w z p : Nat→Fin n→Fin n→R)
    (herr : ∀ i j,g i≠g j→EventuallyAboveSmall (fun t=>z t i j-p t i j))
    (hw : ∀ i j,g i≠g j→∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→0≤w t i j ∧ w t i j≤B)
    (hp : ∃ N,∀ t,N≤t→0≤distinctBucketTotal g (fun i j=>w t i j*p t i j)) :
    EventuallyAboveSmall (fun t=>distinctBucketTotal g (fun i j=>w t i j*z t i j)) := by
  let d : Nat→Fin n→Fin n→R := fun t i j=>w t i j*(z t i j-p t i j)
  have H : EventuallyAboveSmall (fun t=>distinctBucketTotal g (d t)) := by
    apply eventually_above_sum
    intro i
    apply eventually_above_sum
    intro j
    by_cases E : g i=g j
    · intro ε hε
      exact ⟨0,fun t _=>by simp [E];grind⟩
    · have T := eventually_above_mul_limited _ _ (herr i j E) (hw i j E)
      simpa only [E,ite_false,d] using T
  intro δ hδ
  obtain ⟨J,hJ⟩ := H δ hδ
  obtain ⟨N,hN⟩ := hp
  refine ⟨J+N,fun t ht=>?_⟩
  have E : (fun i j=>w t i j*z t i j)=(fun i j=>w t i j*p t i j+d t i j) := by
    funext i j
    dsimp [d]
    grind
  change -δ≤distinctBucketTotal g (fun i j=>w t i j*z t i j)
  rw [E,masked_sum_add]
  have P := hN t (by omega)
  have Q := hJ t (by omega)
  grind

theorem ordered_cross_rank_k_energy {n m r b d : Nat} (hr : 1<r)
    (ix : Fin n→Fin m) (hinj : ∀ a b,ix a=ix b→a=b)
    (g : Fin n→Fin r) (q : Fin n→R)
    (hq : ∀ i,0<q i ∧ 2*q i≤1)
    (hMass : ∀ a,finSum (fun i=>mask (g i) a (q i))=1)
    (s : Nat→R) (hs : ∀ t,0≤s t)
    (X : Nat→Fin m→Fin d→R) (y : Nat→Fin n→Fin d→R)
    (G : Nat→Fin n→Fin b→R) (G0 : Fin n→Fin b→R)
    (hG : ∀ i j,RealConverges (fun t=>G t i j) (G0 i j))
    (hWeight : ∀ i j,g i≠g j→(r:R)*(-(dot (G0 i) (G0 j)))=q i*q j)
    (hKernel : ∃ N,∀ t,N≤t→∀ a j,finSum (fun i=>G t i a*y t i j)=0)
    (hError : ∀ i j,g i≠g j→EventuallyAboveSmall
      (fun t=>s t*dot (X t (ix i)) (X t (ix j))-s t*dot (y t i) (y t j)))
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((r:R)*(r:R)-(r:R))-ε≤
      finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s t*dot (X t i) (X t j)))) := by
  let M : R := (r:R)*(r:R)-(r:R)
  let K : R := 4*M
  let w : Nat→Fin n→Fin n→R := fun t i j=>(r:R)*(-(dot (G t i) (G t j)))
  let w0 : Fin n→Fin n→R := fun i j=>(r:R)*(-(dot (G0 i) (G0 j)))
  let z : Nat→Fin n→Fin n→R := fun t i j=>s t*dot (X t (ix i)) (X t (ix j))
  let p : Nat→Fin n→Fin n→R := fun t i j=>s t*dot (y t i) (y t j)
  let v : Nat→Fin n→Fin n→R := fun t i j=>φ (z t i j)
  let E : Nat→R := fun t=>finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s t*dot (X t i) (X t j))))
  have hrR : (1:R)<(r:R) := by
    change ofRat 1 < ofRat (r:Rat)
    apply (rat_lt_iff 1 (r:Rat)).mpr
    exact_mod_cast hr
  have hr0 : 0<(r:R) := by grind
  have hM : 0<M := by
    have H := AwgnFieldToolkit.mul_pos hr0 (show 0<(r:R)-1 by grind)
    dsimp [M]
    grind
  have hK : 0<K := by dsimp [K]; grind
  have hmc : (1/4:R)*K=M := by dsimp [K]; grind
  have hWlim : ∀ i j,RealConverges (fun t=>w t i j) (w0 i j) :=
    fun i j=>limit_mul _ _ _ _ (limit_const _) (limit_neg _ _ (limit_dot _ _ _ _ (hG i) (hG j)))
  have hcap i j (ei : g i≠g j) : w0 i j≤1/4 := by
    have I := hq i
    have J := hq j
    have E := hWeight i j ei
    change w0 i j=q i*q j at E
    rw [E]
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
      (show q i≤1/2 by grind) (AwgnFieldToolkit.le_of_lt J.1)
    have H' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show q j≤1/2 by grind) (show (0:R)≤1/2 by grind)
    grind
  have hpos i j (ei : g i≠g j) : 0<w0 i j := by
    change 0<(r:R)*(-(dot (G0 i) (G0 j)))
    rw [hWeight i j ei]
    exact AwgnFieldToolkit.mul_pos (hq i).1 (hq j).1
  have hMass0 : distinctBucketTotal g w0=M := by
    have H : distinctBucketTotal g w0=distinctBucketTotal g (fun i j=>q i*q j) := by
      unfold distinctBucketTotal
      congr
      funext i
      congr
      funext j
      by_cases h : g i=g j
      · simp [h]
      · simp only [h,ite_false,w0,hWeight _ _ h]
    rw [H]
    exact distinct_bucket_unit_mass g q hMass
  have hmL := limit_masked_pair_sum g w w0 hWlim
  rw [hMass0] at hmL
  have hwBound i j (h : g i≠g j) : ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→0≤w t i j ∧ w t i j≤B := by
    obtain ⟨B,hB,A,hA⟩ := eventual_bound _ _ (hWlim i j)
    obtain ⟨Z,hZ⟩ := limit_strict_positive_eventually (hWlim i j) (hpos i j h)
    exact ⟨B,hB,A+Z,fun t ht=>⟨AwgnFieldToolkit.le_of_lt (hZ t (by omega)),(hA t (by omega)).2⟩⟩
  have hS : EventuallyAboveSmall (fun t=>distinctBucketTotal g (fun i j=>w t i j*z t i j)) := by
    apply masked_weighted_error_transfer g w z p hError hwBound
    obtain ⟨N,hN⟩ := hKernel
    refine ⟨N,fun t ht=>?_⟩
    have J := cross_weighted_score_certified g (G t) (y t) (hN t ht)
    have hsc := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hr0) (hs t)
    have H := AwgnFieldToolkit.mul_nonneg hsc J
    rw [←masked_sum_scale] at H
    have E : (fun i j=>((r:R)*s t)*(-(dot (G t i) (G t j))*dot (y t i) (y t j)))=
        (fun i j=>w t i j*p t i j) := by
      funext i j
      dsimp [w,p]
      grind
    rwa [E] at H
  have ht : ∃ N,∀ t,N≤t→∀ i j,g i≠g j→0≤w t i j ∧ 0≤v t i j ∧ 1+z t i j≤v t i j := by
    apply cofinite_all_coordinates
    intro i
    apply cofinite_all_coordinates
    intro j
    by_cases h : g i=g j
    · exact ⟨0,fun _ _ hn=>False.elim (hn h)⟩
    · obtain ⟨A,hA⟩ := limit_strict_positive_eventually (hWlim i j) (hpos i j h)
      exact ⟨A,fun t ht _=>⟨AwgnFieldToolkit.le_of_lt (hA t ht),hφ0 _,hφ1 _⟩⟩
  have hE t : 0≤E t := finSum_nonneg _ (fun i=>finSum_nonneg _ (fun j=>by
    split
    · exact AwgnFieldToolkit.le_refl
    · exact hφ0 _))
  have hu t : distinctBucketTotal g (v t)≤E t :=
    bucket_energy_subset_distinct ix hinj g (fun i j=>φ (s t*dot (X t i) (X t j))) (fun _ _=>hφ0 _)
  exact eventual_masked_tangent_bound g w z v E M (1/4) K hM (by grind) hK hmc hE hmL
    (fun i j h=>⟨w0 i j,hWlim i j,hcap i j h⟩) ht hS hu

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
