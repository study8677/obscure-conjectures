import AWGNMovingOrthogonalBlock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left)

/-- Move the signed linear combination into a sum of absolute caps. -/
theorem weighted_axis_abs_linear {m d : Nat} (A : Fin m→Fin d→R) (c : Fin m→R)
    (x : Fin d→R) (s : R) (B : Fin m→R) (h : ∀ i,realAbs (s*dot x (A i))≤B i) :
    realAbs (s*dot x (coordinates A c))≤finSum (fun i=>realAbs (c i)*B i) := by
  rw [dot_coordinates,←finSum_scale]
  have E : (fun i=>s*(c i*dot x (A i)))=fun i=>c i*(s*dot x (A i)) := by funext i;grind
  rw [E]
  exact abs_sum_of_caps _ _ (fun i=>abs_product_of_caps _ _ _ _
    (show realAbs (c i)≤realAbs (c i) by grind) (h i))

theorem weighted_axis_abs_uniform {m d : Nat} (A : Fin m→Fin d→R) (c : Fin m→R)
    (x : Fin d→R) (s B : R) (h : ∀ i,realAbs (s*dot x (A i))≤B) :
    realAbs (s*dot x (coordinates A c))≤coordSize c*B := by
  have H := weighted_axis_abs_linear A c x s (fun _=>B) h
  have E : (fun i=>realAbs (c i)*B)=(fun i=>B*realAbs (c i)) := by funext i;grind
  rw [E,finSum_scale] at H
  unfold coordSize
  grind only

/-- Block-specific differences give exact own-block orthogonality on a tail.
Cross-block centroid and frame scores are bounded with the same deficit
of the two block centers, without controlling unrelated block deficits. -/
theorem convex_block_frame_budget {a b d : Nat}
    (X : Fin (a+1)→Fin d→R) (Y : Fin (b+1)→Fin d→R)
    (p : Fin (a+1)→R) (q : Fin (b+1)→R) (c : Fin a→R) (e : Fin b→R) (s K τ : R)
    (pm : finSum p=1) (qm : finSum q=1)
    (qp : ∀ j,0≤q j)
    (hτ : 0<τ) (hWeights : ∀ i j,τ≤p i*q j)
    (cap : ∀ i j,s*dot (X i) (Y j)≤K) :
    let E := K-s*dot (coordinates X p) (coordinates Y q)
    (0≤E) ∧
    realAbs (s*dot (coordinates (affineDifferences X) c) (coordinates Y q))≤coordSize c*(E/τ) ∧
    realAbs (s*dot (coordinates (affineDifferences X) c) (coordinates (affineDifferences Y) e))≤
      coordSize c*coordSize e*(2*(E/τ)) := by
  intro E
  have H := convex_block_difference_slack X Y p q s K τ pm qm hτ hWeights cap
  change (0≤E) ∧
    (∀ i i' j,realAbs (s*dot (fun k=>X i k-X i' k) (Y j))≤E/τ) ∧
    (∀ i i' j j',realAbs (s*dot (fun k=>X i k-X i' k) (fun k=>Y j k-Y j' k))≤2*(E/τ)) at H
  refine ⟨H.1,?_,?_⟩
  · rw [dot_comm]
    apply weighted_axis_abs_uniform
    intro i
    rw [dot_comm]
    have Q := weighted_axis_abs_uniform Y q (affineDifferences X i) s (E/τ)
      (fun j=>H.2.1 i.succ 0 j)
    have id : coordSize q=1 := by
      unfold coordSize
      have F : (fun j=>realAbs (q j))=q := by
        funext j
        unfold realAbs
        rw [ite_eq_left (qp j)]
      rwa [F]
    rw [id,Lean.Grind.Semiring.one_mul] at Q
    exact Q
  · rw [dot_comm]
    have Q := weighted_axis_abs_uniform (affineDifferences X) c
      (coordinates (affineDifferences Y) e) s (coordSize e*(2*(E/τ))) (fun i=>by
        rw [dot_comm]
        exact weighted_axis_abs_uniform (affineDifferences Y) e (affineDifferences X i)
          s (2*(E/τ)) (fun j=>H.2.2 i.succ 0 j.succ 0))
    exact AwgnFieldToolkit.le_trans Q (by grind only)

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
