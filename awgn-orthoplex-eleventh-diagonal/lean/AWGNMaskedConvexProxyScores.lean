import AWGNPhysicalMaskedProxyReceiver
import AWGNFiniteWeightedRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)

set_option maxHeartbeats 1800000 in
/-- Lift per-atom raw/proxy estimates to a normalized convex source, while
excluding virtual inactive atoms from both scores. -/
theorem masked_convex_proxy_score_tail {a d : Nat}
    (Z : Nat→Fin a→Fin d→R) (F G : Nat→Fin d→R) (θ : Nat→Fin a→R) (live : Fin a→Bool)
    (K : R) (K0 : 0≤K)
    (θ0 : ∀ t i,0≤θ t i) (mass : ∀ t,finSum (fun i=>if live i then θ t i else 0)=1)
    (E : ∀ i,live i=true→RelativeScoreTail (fun t=>dot (Z t i) (G t)) (fun t=>dot (Z t i) (F t)) K) :
    let M := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    RelativeScoreTail (fun t=>dot (M t) (G t)) (fun t=>dot (M t) (F t)) K := by
  intro M
  let w := fun t i=>if live i then θ t i else (0:R)
  let D := fun t i=>if live i then dot (Z t i) (G t) else (0:R)
  let P := fun t i=>if live i then dot (Z t i) (F t) else (0:R)
  have w0 t i : 0≤w t i := by
    cases eq:live i <;> simp only [w,eq,Bool.false_eq_true,ite_false,ite_true]
    · exact AwgnFieldToolkit.le_refl
    · exact θ0 t i
  have Eh i : RelativeScoreTail (fun t=>D t i) (fun t=>P t i) K := by
    cases H:live i
    · have T : RelativeScoreTail (fun _=>0) (fun _=>0) K := by
        refine ⟨fun _=>K0,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,
          limit_const 0,limit_const 0,fun _=>?_⟩
        have Z : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
        have E : (0:R)-0=0 := by grind only
        rw [E,Z]
        grind only
      simpa only [D,P,H,Bool.false_eq_true,ite_false] using T
    · simpa only [D,P,H,ite_true] using E i H
  have H := relative_score_tail_finite_convex_sum D P w K w0 mass Eh
  have map (V : Nat→Fin d→R) :
      (fun t=>dot (M t) (V t))=(fun t=>finSum (fun i=>w t i*(if live i then dot (Z t i) (V t) else 0))) := by
    funext t
    rw [dot_comm];unfold M;rw [AwgnFieldProjection.dot_coordinates]
    congr 1
    funext i
    cases J:live i
    · simp only [maskOwnerSource,w,J,Bool.false_eq_true,ite_false,AwgnFieldProjection.dot_zero_right,AwgnFieldToolkit.mul_zero]
    · simp only [maskOwnerSource,w,J,ite_true,dot_comm (V t)]
  rw [map G,map F]
  exact H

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
