import AWGNTriangleSingletonNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 2000000 in
/-- Correct the positive singleton coefficient and one pair coefficient,
retaining exactly the moving third direction as a residual. The third
column is only a coordinate direction, not an added representative. -/
theorem pair_singleton_moving_ray_coordinates
    (A : Nat→Fin 2→Fin 3→R) (B E : Nat→Fin 3→R)
    (α : Nat→Fin 2→R) (u w z : Nat→R)
    (a b e m : Fin 3→R) (c : R)
    (wp : ∀ t,0<w t) (zp : ∀ t,0<z t) (_up : ∀ t,0<u t)
    (aL : ∀ j,RealConverges (fun t=>u t*A t 1 j) (a j))
    (bL : ∀ j,RealConverges (fun t=>z t*B t j) (b j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (mL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (m j))
    (ind : CoordinateIndependent (Fin.cases b (Fin.cases a (fun _ : Fin 1=>e))))
    (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat,∃ r δ η : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/z (t+J)) c ∧
      RealConverges δ 0 ∧ RealConverges η 0 ∧
      ∀ t j,coordinates (A (t+J))
        (Fin.cases (α (t+J) 0) (fun _ : Fin 1=>α (t+J) 1+δ t*u (t+J)/w (t+J))) j+
        r t*B (t+J) j=η t/w (t+J)*E (t+J) j := by
  let C : Nat→Fin 3→Fin 3→R := fun t=>Fin.cases
    (fun j=>z t*B t j) (Fin.cases (fun j=>u t*A t 1 j) (fun _ : Fin 1=>E t))
  let C0 : Fin 3→Fin 3→R := Fin.cases b (Fin.cases a (fun _ : Fin 1=>e))
  let q : Fin 3→R := Fin.cases c (fun _ : Fin 2=>0)
  have CL i j : RealConverges (fun t=>C t i j) (C0 i j) :=
    Fin.cases (bL j) (Fin.cases (aL j) (fun _=>eL j)) i
  have repr : coordinates C0 q=(fun j=> -(m j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ]
    simp only [q,C0,Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,opp]
    grind only
  obtain ⟨J,d,dL,fit⟩ := moving_square_basis_exact_tail C C0
    (fun t j=> -(w t*coordinates (A t) (α t) j)) _ q ind CL (fun j=>limit_neg _ _ (mL j)) repr
  obtain ⟨K,kp⟩ := limit_strict_positive_eventually (dL 0) cp
  let T := K+J
  let k := fun t=>t+K
  let r := fun t=>d (k t) 0*z (t+T)/w (t+T)
  have times t : k t+J=t+T := by dsimp [k,T];omega
  have dpos t : 0<d (k t) 0 := kp _ (by dsimp [k];omega)
  have wn t : w (t+T)≠0 := by have H:=wp (t+T);grind only
  have zn t : z (t+T)≠0 := by have H:=zp (t+T);grind only
  let δ := fun t=>d (k t) 1
  let η := fun t=> -(d (k t) 2)
  refine ⟨T,r,δ,η,fun t=>?_,?_,convergence_after_common_tail _ _ (dL 1) K,?_,?_⟩
  · exact (dual_positive_quantities_nonzero _ _
      (AwgnFieldToolkit.mul_pos (dpos t) (zp (t+T))) (wp (t+T))).2.2.2
  · have l := convergence_after_common_tail _ _ (dL 0) K
    have E : (fun t=>w (t+T)*r t/z (t+T))=(fun t=>d (k t) 0) := by
      funext t
      have D := div_mul_cancel (a:=d (k t) 0*z (t+T)) (wn t)
      have Zi := div_mul_cancel (a:=1) (zn t)
      dsimp [r]
      grind only
    rwa [E]
  · have L := limit_neg _ _ (convergence_after_common_tail _ _ (dL 2) K)
    change RealConverges η (-(0:R)) at L
    rwa [show -(0:R)=0 by grind only] at L
  · intro t j
    have H := congrFun (fit (k t)) j
    rw [times] at H
    have Exp : ∀ (A : Fin 2→Fin 3→R) (c : Fin 2→R),
        coordinates A c j=c 0*A 0 j+c 1*A 1 j := by
      intro A c
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    have E0 : coordinates (C (t+T)) (d (k t)) j=
        d (k t) 0*(z (t+T)*B (t+T) j)+
        (d (k t) 1*(u (t+T)*A (t+T) 1 j)+d (k t) 2*E (t+T) j) := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [E0,Exp] at H
    rw [Exp]
    simp only [Fin.cases_zero]
    change α (t+T) 0*A (t+T) 0 j+(α (t+T) 1+δ t*u (t+T)/w (t+T))*A (t+T) 1 j+
      r t*B (t+T) j=η t/w (t+T)*E (t+T) j
    have D := div_mul_cancel (a:=δ t*u (t+T)) (wn t)
    have R := div_mul_cancel (a:=d (k t) 0*z (t+T)) (wn t)
    have U := div_mul_cancel (a:=η t) (wn t)
    have I := div_mul_cancel (a:=1) (wn t)
    dsimp [δ,η,r] at *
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
