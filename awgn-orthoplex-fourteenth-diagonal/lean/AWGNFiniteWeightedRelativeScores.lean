import AWGNConvexRelativeScoreSum
import AWGNScaledRowAsymptoticReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 2500000 in
theorem relative_score_tail_finite_convex_sum {n : Nat} (U P w : Nat→Fin n→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (w1 : ∀ t,finSum (w t)=1)
    (h : ∀ i,RelativeScoreTail (fun t=>U t i) (fun t=>P t i) K) :
    RelativeScoreTail (fun t=>finSum (fun i=>w t i*U t i)) (fun t=>finSum (fun i=>w t i*P t i)) K := by
  classical
  let a := fun i=>Classical.choose (h i).2
  let b := fun i=>Classical.choose (Classical.choose_spec (h i).2)
  have Q i := Classical.choose_spec (Classical.choose_spec (h i).2)
  let A := fun t=>finSum (fun i=>a i t)
  let B := fun t=>finSum (fun i=>b i t)
  have LA : RealConverges A 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum (fun t i=>a i t) (fun _=>0)
      (fun i=>(Q i).2.2.1)
  have LB : RealConverges B 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum (fun t i=>b i t) (fun _=>0)
      (fun i=>(Q i).2.2.2.1)
  have A0 t := AwgnFieldProjection.finSum_nonneg (fun i=>a i t) (fun i=>(Q i).1 t)
  have B0 t := AwgnFieldProjection.finSum_nonneg (fun i=>b i t) (fun i=>(Q i).2.1 t)
  let g := fun t i=>w t i*(K-U t i)
  have g0 t i : 0≤g t i := mul_nonneg (w0 t i) (by have H:=(h i).1 t;grind only)
  have gap t : K-finSum (fun i=>w t i*U t i)=finSum (g t) := by
    unfold g
    have E : (fun i=>w t i*(K-U t i))=(fun i=>K*w t i-w t i*U t i) := by funext i;grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,w1]
    grind only
  refine ⟨fun t=>?_,A,B,A0,B0,LA,LB,fun t=>?_⟩
  · have E := AwgnFieldProjection.finSum_nonneg (g t) (g0 t)
    rw [←gap] at E
    grind only
  · rw [←AwgnFieldProjection.finSum_sub]
    rw [gap]
    have E := abs_sum_of_caps (fun i=>w t i*U t i-w t i*P t i)
      (fun i=>A t*g t i+b i t) (fun i=>by
        have z : w t i*U t i-w t i*P t i=w t i*(U t i-P t i) := by grind only
        rw [z,site_abs_mul_nonnegative _ _ (w0 t i)]
        have H := mul_le_mul_of_nonneg_left ((Q i).2.2.2.2 t) (w0 t i)
        have T := mul_le_mul_of_nonneg_right
          (nonnegative_finSum_term_le _ (fun i=>(Q i).1 t) i) (g0 t i)
        have D := nonnegative_finSum_term_le _ (w0 t) i
        rw [w1] at D
        have R0 := mul_le_mul_of_nonneg_right D ((Q i).2.1 t)
        dsimp [g] at *
        grind only)
    rw [AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale] at E
    exact E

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
