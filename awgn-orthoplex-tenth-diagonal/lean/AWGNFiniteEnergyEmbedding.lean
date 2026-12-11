import AWGNMaskedTensor
import AWGNRawEnergyCertificate

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_le finSum_zero finSum_nonneg finSum_single)
local notation "R" => RatCompletion

theorem fin_sum_injective_bound {n m : Nat} (ix : Fin n→Fin m)
    (hi : ∀ a b,ix a=ix b→a=b) (f : Fin m→R) (hf : ∀ i,0≤f i) :
    finSum (fun i=>f (ix i))≤finSum f := by
  rw [←bucket_total ix (fun i=>f (ix i))]
  apply finSum_le
  intro j
  by_cases H : ∃ i,ix i=j
  · obtain ⟨i,ei⟩ := H
    have E : (fun k=>mask (ix k) j (f (ix k)))=(fun k=>if k=i then f (ix k) else 0) := by
      funext k
      by_cases eq : k=i
      · subst k
        simp [mask,ei]
      · have N : ix k≠j := fun e=>eq (hi k i (e.trans ei.symm))
        simp [mask,N,eq]
    rw [E,finSum_single,ei]
    exact AwgnFieldToolkit.le_refl
  · have E : (fun k=>mask (ix k) j (f (ix k)))=(fun _=>0) := by
      funext k
      have N : ix k≠j := fun e=>H ⟨k,e⟩
      simp [mask,N]
    rw [E,finSum_zero]
    exact hf j

theorem bucket_energy_subset_distinct {n m r : Nat} (ix : Fin n→Fin m)
    (hix : ∀ a b,ix a=ix b→a=b) (lab : Fin n→Fin r) (f : Fin m→Fin m→R)
    (hf : ∀ i j,0≤f i j) :
    distinctBucketTotal lab (fun i j=>f (ix i) (ix j))≤
      finSum (fun i=>finSum (fun j=>if i=j then 0 else f i j)) := by
  unfold distinctBucketTotal
  let u : Fin m→Fin m→R := fun i j=>if i=j then 0 else f i j
  have HU i j : 0≤u i j := by
    unfold u
    split
    · exact AwgnFieldToolkit.le_refl
    · exact hf i j
  calc
    _ ≤ finSum (fun i=>finSum (fun j=>u (ix i) (ix j))) :=
      finSum_le _ _ (fun i=>finSum_le _ _ (fun j=>by
        by_cases E : lab i=lab j
        · simpa only [E,ite_true] using HU (ix i) (ix j)
        · have N : ix i≠ix j := fun H=> E (congrArg lab (hix i j H))
          simp [E,u,N]))
    _ ≤ finSum (fun i=>finSum (u (ix i))) :=
      finSum_le _ _ (fun i=>fin_sum_injective_bound ix hix (u (ix i)) (HU (ix i)))
    _ ≤ _ := fin_sum_injective_bound ix hix (fun i=>finSum (u i))
      (fun i=>finSum_nonneg _ (HU i))

theorem limit_strict_positive_eventually {f : Nat→R} {a : R}
    (h : RealConverges f a) (ha : 0<a) : ∃ N,∀ t,N≤t→0<f t := by
  obtain ⟨N,H⟩ := h a ha
  exact ⟨N,fun t ht=>by have J:=H t ht;grind⟩

theorem eventually_above_mul_limited (f w : Nat→R)
    (h : EventuallyAboveSmall f)
    (hw : ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→0≤w t ∧ w t≤B) :
    EventuallyAboveSmall (fun t=>w t*f t) := by
  obtain ⟨B,hB,N,hN⟩ := hw
  intro ε he
  let δ := ε/B
  have eq : δ*B=ε := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hδ : 0<δ := by
    by_cases hd : 0<δ
    · exact hd
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show δ≤0 by grind)
      (AwgnFieldToolkit.le_of_lt hB)
    rw [eq,AwgnFieldToolkit.zero_mul] at T
    grind
  obtain ⟨J,hJ⟩ := h δ hδ
  refine ⟨N+J,fun t ht=>?_⟩
  obtain ⟨w0,wB⟩ := hN t (by omega)
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hJ t (by omega)) w0
  have H' := AwgnFieldToolkit.mul_le_mul_of_nonneg_right wB (AwgnFieldToolkit.le_of_lt hδ)
  grind

theorem limit_masked_pair_sum {n r : Nat} (g : Fin n→Fin r)
    (v : Nat→Fin n→Fin n→R) (v0 : Fin n→Fin n→R)
    (h : ∀ i j,RealConverges (fun t=>v t i j) (v0 i j)) :
    RealConverges (fun t=>distinctBucketTotal g (v t)) (distinctBucketTotal g v0) := by
  apply limit_finSum
  intro i
  apply limit_finSum
  intro j
  by_cases H : g i=g j
  · simpa only [H,ite_true] using limit_const (0:R)
  · simpa only [H,ite_false] using h i j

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
