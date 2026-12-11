import AWGNMaskedVirtualOwnerReceiver
import AWGNRelativeScoreFinitePrefix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 2200000 in
theorem scaled_row_relative_score_unit_override {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (M F : Nat→Fin d→R) (ρ : Nat→Fin n→R) (special : Fin n→Bool) (K C D : R)
    (ρp : ∀ t i,0<ρ t i) (C0 : 0≤C) (D0 : 0≤D)
    (ρ1 : ∀ t i,special i=true→1≤ρ t i)
    (small : ∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0)
    (force : ∀ i,RealConverges (fun t=>realAbs (dot (M t) (W t i))/ρ t i) 0)
    (srow : ∀ i j,special i=true→special j=false→
      RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j) 0)
    (ssame : ∀ i j,special i=true→special j=true→
      RealConverges (fun t=>realAbs (axisDefect (W t) i j)) 0)
    (sforce : ∀ i,special i=true→RealConverges (fun t=>realAbs (dot (M t) (W t i))) 0)
    (cap : ∀ t,dot (M t) (F t)≤K)
    (recv : ∀ t,finSum (fun i=>(if special i then 1 else ρ t i)*realAbs (dot (W t i) (F t)))≤
      C*(K-dot (M t) (F t))+D) :
    RelativeScoreTail (fun t=>dot (M t) (F t))
      (fun t=>dot (orthogonalResidual (W t) (hw t) (M t)) (orthogonalResidual (W t) (hw t) (F t))) K := by
  let Rho := fun t i=>if special i then (1:R) else ρ t i
  have pp t i : 0<Rho t i := by
    unfold Rho
    split
    · grind only
    · exact ρp t i
  have Sm i j : RealConverges (fun t=>realAbs (axisDefect (W t) i j)*Rho t j/Rho t i) 0 := by
    have divOne : ∀ r:R,r/1=r := by intro r;grind only
    cases I:special i <;> cases J:special j
    · simpa only [Rho,I,J,Bool.false_eq_true,ite_false] using small i j
    · simp only [Rho,I,J,Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Semiring.mul_one]
      apply scaled_bound_limit_zero _ _ (small i j)
      · intro t
        have H := mul_nonneg (realAbs_bounds (axisDefect (W t) i j)).1
          (le_of_lt (inverse_positive_of_positive _ (ρp t i)))
        grind only
      · intro t
        have X := mul_le_mul_of_nonneg_left (ρ1 t j J) (realAbs_bounds (axisDefect (W t) i j)).1
        have Y := mul_le_mul_of_nonneg_right X (le_of_lt (inverse_positive_of_positive _ (ρp t i)))
        grind only
    · simpa only [Rho,I,J,Bool.false_eq_true,ite_false,ite_true,divOne] using srow i j I J
    · simpa only [Rho,I,J,ite_true,Lean.Grind.Semiring.mul_one,divOne] using ssame i j I J
  have Fr i : RealConverges (fun t=>realAbs (dot (M t) (W t i))/Rho t i) 0 := by
    cases I:special i
    · simpa only [Rho,I,Bool.false_eq_true,ite_false] using force i
    · simpa only [Rho,I,ite_true,show ∀ r:R,r/1=r by intro r;grind only] using sforce i I
  obtain ⟨J,h⟩ := scaled_row_relative_score_tail W hw M F Rho K C D pp C0 D0 Sm Fr cap recv
  exact relative_score_tail_remove_shift _ _ K J cap h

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
