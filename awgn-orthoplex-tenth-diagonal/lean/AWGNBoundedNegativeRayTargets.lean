import AWGNSingleUnusedPolarRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 3500000 in
theorem bounded_relative_scores_on_common_negative_ray {k d : Nat}
    (U P : Nat→Fin k→Fin d→R) (K : R)
    (w : Nat→Fin k→R) (Ω c : Fin k→R) (x : Fin d→R) (c0 : ∀ i,0≤c i)
    (Ωp : ∀ i,0<Ω i) (wL : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (pL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (-(c i*x j)))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    HasTargetDotEdges k U := by
  let γ := fun i=>(-(c i))/Ω i
  have γn i : γ i≤0 := by
    dsimp [γ]
    have H := c0 i
    have P := inverse_positive_of_positive _ (Ωp i)
    have N := mul_nonneg H (le_of_lt P)
    grind only
  have lim i j : RealConverges (fun t=>P t i j) (γ i*x j) := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (Ωp i) (wL i) (pL i j)
    have E : (-(c i*x j))/Ω i=γ i*x j := by dsimp [γ];grind only
    rwa [E] at H
  let pairs := withinList (List.finRange k)
  have ne e (em : e∈pairs) : e.1≠e.2 := (within_pair_mem _ e em).2.2 (List.nodup_finRange _)
  let r : Fin k×Fin k→R := fun e=>dot x x*γ e.1*γ e.2
  have score e (em : e∈pairs) : RealConverges (fun t=>dot (U t e.1) (U t e.2)) (r e) := by
    have H := limit_dot _ _ _ _ (lim e.1) (lim e.2)
    rw [line_dot_product] at H
    exact relative_score_tail_limit (rel _ _ (ne e em)) H
  have sn : 0≤realListSum pairs r := PlanarAux.planar_fold_nonneg pairs _ (fun e _=>by
    have X := AwgnFieldProjection.dot_self_nonneg x
    have A := γn e.1
    have B := γn e.2
    have C := mul_nonneg (show 0≤ -γ e.1 by grind only) (show 0≤ -γ e.2 by grind only)
    have H := mul_nonneg X C
    dsimp [r]
    grind only)
  have count : k*(k-1)≤2*pairs.length := by
    have E := within_list_count (List.finRange k)
    rw [List.length_finRange] at E
    change k*(k-1)≤2*(withinList (List.finRange k)).length
    simpa only [Nat.mul_sub,Nat.mul_one] using (show k*k-k≤2*(withinList (List.finRange k)).length by omega)
  exact ⟨pairs,count,within_oriented_unique (List.finRange k) (List.nodup_finRange _),ne,r,score,sn⟩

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
