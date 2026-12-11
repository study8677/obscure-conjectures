import AWGNMovingComplementExactZero

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 3600000 in
theorem moving_full_normal_exact_cancel {n m : Nat}
    (W : Nat→Fin n→Fin (n+m)→R) (W0 : Fin n→Fin (n+m)→R)
    (E : Fin m→Fin (n+m)→R) (C : Nat→Fin m→Fin (n+m)→R)
    (U : Nat→Fin (n+m)→R) (p : Fin (n+m)→R) (c : Fin m→R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E)
    (cross : ∀ i j,dot (W0 i) (E j)=0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (CL : ∀ i j,RealConverges (fun t=>C t i j) (E i j))
    (UL : ∀ j,RealConverges (fun t=>U t j) (p j))
    (cn : ∀ t i j,dot (W t i) (C t j)=0) (un : ∀ t i,dot (W t i) (U t)=0)
    (rep : coordinates E c=(fun j=> -(p j))) :
    ∃ J : Nat,∃ b : Nat→Fin m→R,
      (∀ i,RealConverges (fun t=>b t i) (c i)) ∧
      (∀ t j,U (t+J) j+coordinates (C (t+J)) (b t) j=0) := by
  obtain ⟨J,b,bL,bb,_⟩ := moving_independent_probe_cancel C E U p c EI CL UL rep
  obtain ⟨M,HM⟩ := moving_normal_space_probes_exact_zero W W0 E WI EI cross WL
  refine ⟨M+J,fun t=>b (t+M),fun i=>convergence_after_common_tail _ _ (bL i) M,?_⟩
  intro t j
  rw [show t+(M+J)=(t+M)+J by omega]
  let tt := t+M
  let x := fun j=>U (tt+J) j+coordinates (C (tt+J)) (b tt) j
  have wn i : dot (W (tt+J) i) x=0 := by
    dsimp only [x]
    rw [AwgnFieldProjection.dot_add_right,un,AwgnFieldProjection.dot_coordinates]
    have E : (fun l=>b tt l*dot (W (tt+J) i) (C (tt+J) l))=(fun _=>0) := by
      funext l;rw [cn,AwgnFieldToolkit.mul_zero]
    rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  exact HM (tt+J) (by dsimp [tt];omega) x wn (bb tt) j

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
