import AWGNMovingComplementExactZero
import AWGNNestedCompactGaugeGap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 2200000 in
theorem moving_nested_complement_exact_cancel {n m : Nat}
    (W : Nat→Fin n→Fin (n+m)→R) (W0 : Fin n→Fin (n+m)→R)
    (E : Fin m→Fin (n+m)→R) (C : Nat→Fin m→Fin (n+m)→R)
    (U : Nat→Fin (n+m)→R) (p : Fin (n+m)→R) (j0 : Fin m) (c : R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E)
    (cross : ∀ i j,dot (W0 i) (E j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (CL : ∀ i j,RealConverges (fun t=>C t i j) (E i j))
    (UL : ∀ j,RealConverges (fun t=>U t j) (p j))
    (cn : ∀ t i j,dot (W t i) (C t j)=0) (un : ∀ t i,dot (W t i) (U t)=0)
    (cp : 0<c) (opp : ∀ j,p j= -(c*E j0 j)) :
    ∃ J : Nat,∃ b : Nat→Fin m→R,
      RealConverges (fun t=>b t j0) c ∧ (∀ t,0<b t j0) ∧
      (∀ i,i≠j0→RealConverges (fun t=>b t i) 0) ∧
      (∀ t j,U (t+J) j+coordinates (C (t+J)) (b t) j=0) := by
  let v : Fin m→R := fun i=>if i=j0 then c else 0
  have rep : coordinates E v=(fun j=> -(p j)) := by
    funext j
    unfold coordinates
    have Rep : (fun i=>v i*E i j)=(fun i=>if i=j0 then c*E j0 j else 0) := by
      funext i;by_cases h : i=j0
      · subst i;simp only [v,ite_true]
      · simp only [v,h,ite_false,AwgnFieldToolkit.zero_mul]
    rw [Rep,AwgnFieldProjection.finSum_single,opp]
    grind only
  obtain ⟨J,b,bL,bb,_⟩ := moving_independent_probe_cancel C E U p v EI CL UL rep
  have bc : RealConverges (fun t=>b t j0) c := by simpa only [v,ite_true] using bL j0
  obtain ⟨N,HN⟩ := limit_strict_positive_eventually bc cp
  obtain ⟨M,HM⟩ := moving_normal_space_probes_exact_zero W W0 E WI EI cross WL
  let T := N+M
  have shift t : t+(T+J)=(t+T)+J := by omega
  refine ⟨T+J,fun t=>b (t+T),convergence_after_common_tail _ _ bc T,fun t=>HN _ (by dsimp [T];omega),?_,?_⟩
  · intro i hi
    have E : v i=0 := by simp only [v,hi,ite_false]
    have H := bL i
    rw [E] at H
    exact convergence_after_common_tail _ _ H T
  · intro t j
    rw [shift t]
    let tt := t+T
    let x := fun j=>U (tt+J) j+coordinates (C (tt+J)) (b tt) j
    have wn i : dot (W (tt+J) i) x=0 := by
      dsimp only [x]
      rw [AwgnFieldProjection.dot_add_right,un,AwgnFieldProjection.dot_coordinates]
      have E : (fun l=>b tt l*dot (W (tt+J) i) (C (tt+J) l))=(fun _=>0) := by
        funext l;rw [cn,AwgnFieldToolkit.mul_zero]
      rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    exact HM (tt+J) (by dsimp [tt,T];omega) x wn (bb tt) j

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
