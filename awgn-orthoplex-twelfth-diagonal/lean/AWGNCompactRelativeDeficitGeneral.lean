import AWGNTwoMacroLineRoutes
import AWGNRescaledOpposingDeficit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_nonneg)

theorem compact_relative_deficit_general {d : Nat}
    (U V P Q : Nat→Fin d→R) (w u : Nat→R) (K : R) (p q : Fin d→R)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t)
    (wu : RealConverges (fun t=>w t*u t) 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>u t*Q t j) (q j))
    (H : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K) :
    RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (-(dot p q)) := by
  obtain ⟨cap,er,ea,er0,ea0,erL,eaL,err⟩ := H
  let g := fun t=>w t*u t
  have g0 t : 0≤g t := mul_nonneg (w0 t) (u0 t)
  have ZL := limit_dot _ _ _ _ pL qL
  have DD : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t*Q t j))=
      (fun t=>g t*dot (P t) (Q t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    dsimp [g]
    grind only
  rw [DD] at ZL
  let C := fun t=>g t*dot (U t) (V t)-g t*K
  let Pr := fun t=>g t*dot (P t) (Q t)-g t*K
  have gKL : RealConverges (fun t=>g t*K) 0 := by
    simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wu (limit_const K)
  have EL : RealConverges (fun t=>g t*ea t) 0 := by
    simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wu eaL
  have CL : RealConverges C (dot p q) := by
    apply raw_score_limit_of_projected 0 _ erL EL er0 (fun t=>mul_nonneg (g0 t) (ea0 t))
    · intro t
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap t) (g0 t)
      dsimp [C]
      grind only
    · simpa only [show dot p q-(0:R)=dot p q by grind only] using (limit_sub _ _ _ _ ZL gKL : RealConverges Pr (dot p q-0))
    · intro t
      have E : C t-Pr t=g t*(dot (U t) (V t)-dot (P t) (Q t)) := by dsimp [C,Pr];grind only
      rw [E,site_abs_mul_nonnegative _ _ (g0 t)]
      have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (err t) (g0 t)
      dsimp [C]
      grind only
  have E : (fun t=> -(C t))=(fun t=>w t*u t*(K-dot (U t) (V t))) := by
    funext t
    dsimp [C,g]
    grind only
  rw [←E]
  exact limit_neg _ _ CL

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
