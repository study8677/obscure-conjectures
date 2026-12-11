import AWGNBoundedNegativeRayTargets
import AWGNCompactRankOneFamilyRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_pos le_of_lt)

theorem guarded_first_macro_negative_ray_branch {d k : Nat}
    (M P : Nat→Fin (k+1)→Fin d→R) (K : R)
    (w : Nat→Fin (k+1)→R) (g c : Fin (k+1)→R)
    (e : Fin d→R) (ep : 0<dot e e)
    (w0 : ∀ t i,0≤w t i) (g00 : 0≤g 0) (cp : ∀ i,0≤c i)
    (tail : ∀ i : Fin k,0<g i.succ)
    (nz : g 0=0→∃ j,-(c 0*e j)≠0)
    (wL : ∀ i,RealConverges (fun t=>w t i) (g i))
    (pL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (-(c i*e j)))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K) :
    HasTargetDotEdges (k+1) M ∨
    (g 0=0 ∧ 0<c 0 ∧ ∀ i : Fin k,c i.succ=0) := by
  by_cases e0 : 0<g 0
  · have weights i : 0<g i := Fin.cases (motive:=fun i=>0<g i) e0 tail i
    exact Or.inl (bounded_relative_scores_on_common_negative_ray M P K w g c e cp weights wL pL rel)
  · have z : g 0=0 := by grind only
    have cP : 0<c 0 := by
      obtain ⟨j,H⟩ := nz z
      have n : c 0≠0 := fun x=>H (by rw [x,AwgnFieldToolkit.zero_mul];grind only)
      have C := cp 0
      grind only
    refine Or.inr ⟨z,cP,fun i=>?_⟩
    have B := normalized_relative_pair_score_nonpositive
      (fun t=>dot (M t 0) (M t i.succ)) (fun t=>P t 0) (fun t=>P t i.succ)
      (fun t=>w t 0) (fun t=>w t i.succ) K (g 0) (g i.succ) (fun j=> -(c 0*e j)) (fun j=> -(c i.succ*e j))
      (rel _ _ (Ne.symm (Fin.succ_ne_zero i))) (fun t=>w0 t _) (fun t=>w0 t _) (wL _) (wL _)
      (by rw [z,AwgnFieldToolkit.zero_mul]) (pL 0) (pL i.succ)
    have identity (z : R) : (fun j=> -(z*e j))=(fun j=>(-z)*e j) := by funext j;grind only
    rw [identity,identity,dot_scale_left_real,dot_scale_right_real] at B
    by_cases zz : c i.succ=0
    · exact zz
    · have H := cp i.succ
      have J := mul_pos cP (mul_pos (show 0<c i.succ by grind only) ep)
      grind only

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
