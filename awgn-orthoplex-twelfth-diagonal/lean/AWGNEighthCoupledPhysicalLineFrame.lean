import AWGNEighthCoupledLineScoreRoutes
import AWGNEighthPairSingletonNormalConsequences

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt mul_pos)

theorem moving_normal_scaled_residual_perpendicular {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (P : Nat→Fin d→R) (κ : Nat→R) (p : Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (pL : ∀ j,RealConverges (fun t=>κ t*P t j) (p j))
    (pn : ∀ t i,dot (W t i) (P t)=0) :
    ∀ i,dot (W0 i) p=0 := by
  intro i
  have H := limit_dot _ _ _ _ (WL i) pL
  have I : (fun t=>dot (W t i) (fun j=>κ t*P t j))=(fun _=>0) := by
    funext t
    rw [dot_scale_right_real,pn,AwgnFieldToolkit.mul_zero]
  rw [I] at H
  exact limit_unique _ _ _ H (limit_const 0)

theorem fixed_probe_scaled_limit_perpendicular {d : Nat}
    (e p : Fin d→R) (P : Nat→Fin d→R) (κ : Nat→R)
    (pL : ∀ j,RealConverges (fun t=>κ t*P t j) (p j))
    (orth : ∀ t,dot e (P t)=0) : dot e p=0 := by
  have H := limit_dot _ _ _ _ (fun j=>limit_const (e j)) pL
  have I : (fun t=>dot e (fun j=>κ t*P t j))=(fun _=>0) := by
    funext t
    rw [dot_scale_right_real,orth,AwgnFieldToolkit.mul_zero]
  rw [I] at H
  exact limit_unique _ _ _ H (limit_const 0)

theorem pair_opposite_polar_zero {d : Nat} (p b c : Fin d→R) (q : R) (qp : 0<q)
    (op : ∀ j,c j= -(q*b j)) (hb : dot p b≤0) (hc : dot p c≤0) : dot b p=0 := by
  have E : c=(fun j=>(-q)*b j) := by funext j;rw [op];grind only
  rw [E,dot_scale_right_real] at hc
  rw [dot_comm]
  by_cases H : dot p b=0
  · exact H
  · have T := mul_pos qp (show 0< -(dot p b) by grind only)
    grind only

set_option maxHeartbeats 2000000 in
theorem eighth_coupled_physical_union_line {n : Nat}
    (W0 : Fin n→Fin (n+4)→R) (a b c : Fin (n+4)→R)
    (WI : CoordinateIndependent W0)
    (an : ∀ i,dot (W0 i) a=0) (bn : ∀ i,dot (W0 i) b=0) (cn : ∀ i,dot (W0 i) c=0)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c)
    (ab : dot a b=0) (ac : dot a c=0) (bc : dot b c=0) :
    let X : Fin 3→Fin (n+4)→R := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
    let E : Fin (n+3)→Fin (n+4)→R := joinVectors W0 X
    CoordinateIndependent E ∧
    (∀ u : Fin (n+4)→R,(∀ i,dot (W0 i) u=0)→dot a u=0→dot b u=0→dot c u=0→
      ∀ j,dot (E j) u=0) := by
  intro X E
  have x0 i : dot (X i) (X i)≠0 :=
    Fin.cases (show dot a a≠0 by grind only)
      (fun j=>Fin.cases (show dot b b≠0 by grind only) (fun _=>show dot c c≠0 by grind only) j) i
  have orth i j : i≠j→dot (X i) (X j)=0 := by
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i
    · refine Fin.cases (fun H=>False.elim (H rfl)) (fun j=>Fin.cases (fun _=>ab) (fun _ _=>ac) j) j
    · refine Fin.cases (fun _=>(dot_comm _ _).trans ab)
        (fun j=>Fin.cases (fun H=>False.elim (H rfl)) (fun _ _=>bc) j) j
    · refine Fin.cases (fun _=>(dot_comm _ _).trans ac)
        (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans bc) (fun j H=>?_) j) j
      exact False.elim (H (congrArg (fun k : Fin 1=>k.succ.succ) (Subsingleton.elim i j)))
  have wX i j : dot (W0 i) (X j)=0 := Fin.cases (an i)
    (fun j=>Fin.cases (bn i) (fun _=>cn i) j) j
  refine ⟨AwgnFieldProjection.independent_orthogonal_join W0 X WI
    (AwgnFieldProjection.orthogonal_independent X x0 orth) wX,?_⟩
  intro u U A B C j
  refine Fin.addCases (m:=n) (n:=3) (motive:=fun i=>dot (E i) u=0) ?_ ?_ j
  · intro i;simpa only [E,joinVectors,Fin.addCases_left] using U i
  · intro i
    rw [show E (Fin.natAdd n i)=X i by simp only [E,joinVectors,Fin.addCases_right]]
    exact Fin.cases A (fun j=>Fin.cases B (fun _=>C) j) i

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
