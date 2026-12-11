import AWGNDegenerateCommonBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem positive_projected_cross_tail_cap (U W a b : Nat→R) (K : R)
    (hU : ∀ t,U t≤K) (hW : ∀ t,0≤W t)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (err : ∀ t,realAbs (U t-W t)≤a t*(K-U t)+b t) :
    ∃ J,∀ t,J≤t→K-U t≤2*(K+1) ∧ realAbs (W t)≤K+1 := by
  obtain ⟨A,HA⟩ := ha (1/2) (by grind)
  obtain ⟨B,HB⟩ := hb 1 (by grind)
  refine ⟨A+B,fun t ht=>?_⟩
  have h := (HA t (by omega)).1
  have j := (HB t (by omega)).1
  have wa : a t≤1/2 := by grind
  have w1 : a t≤1 := by grind
  have Wcap := upper_projection_from_relative_budget K _ _ _ _ (hU t) w1 (err t)
  have E := relative_deficit_upper K (U t) (W t) (a t) (b t) (hU t) wa (err t)
  have Q := hW t
  have rwW : realAbs (W t)=W t := by unfold realAbs;simp only [Q,ite_true]
  rw [rwW]
  grind

theorem normalized_ray_dot_diverges {d : Nat} (B F : Nat→Fin d→R) (v : Fin d→R) (w : Nat→R)
    (hv : ∀ j,RealConverges (fun t=>F t j) (v j)) (vpos : 0<dot v v)
    (hw : RealConverges w 0) (hw0 : ∀ t,0<w t)
    (eq : ∀ t j,F t j=w t*B t j) :
    DivergesPositively (fun t=>dot (F t) (B t)) := by
  have H := limit_dot _ _ _ _ hv hv
  have Eq : (fun t=>dot (F t) (F t))=(fun t=>w t*dot (F t) (B t)) := by
    funext t
    have F_eq : F t=(fun j=>w t*B t j) := funext (eq t)
    calc
      dot (F t) (F t) = dot (F t) (fun j=>w t*B t j) := congrArg _ F_eq
      _ = _ := dot_scale_right_real _ _ _
  rw [Eq] at H
  exact unscaled_divergence_of_weighted_positive_limit _ _ _ vpos hw0 hw H

theorem line_in_normalized_ray {d : Nat} (A B F : Nat→Fin d→R) (w : Nat→R)
    (hw : ∀ t,0<w t) (eq : ∀ t j,F t j=w t*B t j)
    (line : ∀ t,∃ c:R,A t=(fun j=>c*B t j)) :
    ∀ t,∃ c:R,A t=(fun j=>c*F t j) := by
  intro t
  obtain ⟨c,H⟩ := line t
  have E : (c/w t)*w t=c := AwgnFieldToolkit.div_mul_cancel (by have B:=hw t;grind)
  refine ⟨c/w t,?_⟩
  funext j
  rw [H,eq]
  grind

theorem monochromatic_strict_subsequence (P : Nat→Prop) :
    ∃ σ : Nat→Nat,AwgnBisection.StrictSteps σ ∧
      ((∀ t,P (σ t)) ∨ (∀ t,¬P (σ t))) := by
  classical
  by_cases H : ∀ N,∃ t,N≤t ∧ P t
  · obtain ⟨σ,hσ,J⟩ := strict_steps_of_frequent H
    exact ⟨σ,hσ,Or.inl J⟩
  · have Q : ∃ N,∀ t,N≤t→¬P t := by
      by_cases B : ∃ N,∀ t,N≤t→¬P t
      · exact B
      · exfalso
        apply H
        intro N
        by_cases E : ∃ t,N≤t ∧ P t
        · exact E
        · exact False.elim (B ⟨N,fun t ht hp=>E ⟨t,ht,hp⟩⟩)
    obtain ⟨N,H⟩ := Q
    exact ⟨fun t=>t+N,fun t=>by dsimp;omega,Or.inr (fun t=>H _ (by dsimp;omega))⟩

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
