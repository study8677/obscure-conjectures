import AWGNInactiveMaskedSubsystem

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt le_trans mul_nonneg)

set_option maxHeartbeats 2400000 in
/-- A second unscaled solve suffices for a bounded receiver once the
inactive rows have small total forcing. No lower bound on the original
virtual scales is needed. -/
theorem inactive_unit_projection_coefficients_vanish {n : Nat}
    (dead : Fin n→Bool) (E : Nat→Fin n→Fin n→R) (rhs x : Nat→Fin n→R)
    (Rhs : ∀ i,dead i=true→RealConverges (fun t=>realAbs (rhs t i)) 0)
    (Off : ∀ i j,dead i=true→dead j=false→RealConverges (fun t=>realAbs (E t i j*x t j)) 0)
    (Sm : ∀ i j,dead i=true→dead j=true→RealConverges (fun t=>realAbs (E t i j)) 0)
    (Eq : ∀ t i,x t i=rhs t i+finSum (fun j=>E t i j*x t j)) :
    ∀ i,dead i=true→RealConverges (fun t=>realAbs (x t i)) 0 := by
  let F := fun t i=>if dead i then realAbs (rhs t i) else 0
  let O := fun t i j=>if dead i && !dead j then realAbs (E t i j*x t j) else 0
  let G := fun t i j=>if dead i && dead j then realAbs (E t i j) else 0
  have F0 t i : 0≤F t i := by
    cases h:dead i
    · simp only [F,h,Bool.false_eq_true,ite_false]
      exact AwgnFieldToolkit.le_refl
    · simp only [F,h,ite_true]
      exact (realAbs_bounds _).1
  have FO t i j : 0≤O t i j := by
    dsimp [O];split
    · exact (realAbs_bounds _).1
    · exact AwgnFieldToolkit.le_refl
  have FG t i j : 0≤G t i j := by
    dsimp [G];split
    · exact (realAbs_bounds _).1
    · exact AwgnFieldToolkit.le_refl
  have FL i : RealConverges (fun t=>F t i) 0 := by
    cases h:dead i
    · simpa only [F,h,Bool.false_eq_true,ite_false] using limit_const (0:R)
    · simpa only [F,h,ite_true] using Rhs i h
  have OL i j : RealConverges (fun t=>O t i j) 0 := by
    cases I:dead i <;> cases J:dead j <;>
      simp only [O,I,J,Bool.false_and,Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    · exact limit_const 0
    · exact limit_const 0
    · exact Off i j I J
    · exact limit_const 0
  have GL i j : RealConverges (fun t=>G t i j) 0 := by
    cases I:dead i <;> cases J:dead j <;>
      simp only [G,I,J,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true]
    · exact limit_const 0
    · exact limit_const 0
    · exact limit_const 0
    · exact Sm i j I J
  let r := fun t=>finSum (F t)
  let o := fun t=>finSum (fun i=>finSum (O t i))
  let c := fun t=>finSum (fun i=>finSum (G t i))
  have rl : RealConverges r 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum F (fun _=>0) FL
  have ol : RealConverges o 0 := by
    have H i : RealConverges (fun t=>finSum (O t i)) 0 := by
      simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum _ (fun _=>0) (OL i)
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum _ (fun _=>0) H
  have cl : RealConverges c 0 := by
    have H i : RealConverges (fun t=>finSum (G t i)) 0 := by
      simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum _ (fun _=>0) (GL i)
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum _ (fun _=>0) H
  have O0 t : 0≤o t :=
    AwgnFieldProjection.finSum_nonneg (fun i=>finSum (O t i)) (fun i=>AwgnFieldProjection.finSum_nonneg _ (FO t i))
  have R0 t : 0≤r t := AwgnFieldProjection.finSum_nonneg _ (F0 t)
  have R' t i (h : dead i=true) : (1:R)*realAbs (rhs t i)≤r t := by
    have H := nonnegative_finSum_term_le (F t) (F0 t) i
    simpa only [F,h,ite_true,Lean.Grind.Semiring.one_mul] using H
  have O' t i j (hi : dead i=true) (hj : dead j=false) : (1:R)*realAbs (E t i j*x t j)≤o t := by
    have A := nonnegative_finSum_term_le (O t i) (FO t i) j
    have B := nonnegative_finSum_term_le (fun k=>finSum (O t k)) (fun k=>AwgnFieldProjection.finSum_nonneg _ (FO t k)) i
    simpa only [O,hi,hj,Bool.not_false,Bool.true_and,ite_true,Lean.Grind.Semiring.one_mul] using le_trans A B
  obtain ⟨J,HJ⟩ := cl (1/2) (by grind only)
  have Sm' t (T : J≤t) i (hi : dead i=true) :
      finSum (fun j=>if dead j then realAbs (E t i j)*(1/(1:R)) else 0)≤(1/2)*(1/(1:R)) := by
    have B := nonnegative_finSum_term_le (fun k=>finSum (G t k)) (fun k=>AwgnFieldProjection.finSum_nonneg _ (FG t k)) i
    have C := (HJ t T).1
    have H : (1:R)/1=1 := by grind only
    have D : finSum (G t i)≤(1/2:R) := le_trans B (by grind only)
    simpa only [G,hi,Bool.true_and,H,Lean.Grind.Semiring.mul_one] using D
  have H (t : Nat) (T : J≤t) i (hi : dead i=true) : realAbs (x t i)≤2*(r t+(n:R)*o t) := by
    have Hr : 0≤r t := R0 t
    have L := inactive_masked_subsystem_charge dead (fun _=>1) (rhs t) (x t) (E t) (r t) (o t) (1/2)
      Hr (O0 t) (by grind only) AwgnFieldToolkit.le_refl (fun _=>by change (0:R)<1;grind only)
      (R' t) (O' t) (Sm' t T) (Eq t) i hi
    simpa only [Lean.Grind.Semiring.one_mul] using L
  have Q := limit_add _ _ _ _ rl (dual_scale_const_limit _ (n:R) ol)
  rw [AwgnFieldToolkit.add_zero] at Q
  have S := dual_scale_const_limit _ 2 Q
  intro i hi
  intro ε ep
  obtain ⟨N,NH⟩ := S ε ep
  refine ⟨N+J,fun t h=>?_⟩
  have P:=H t (by omega) i hi
  have U := NH t (by omega)
  have V := (realAbs_bounds (x t i)).1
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
