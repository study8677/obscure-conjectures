import AWGNStableThreeReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos mul_nonneg div_mul_cancel le_of_lt)

set_option maxHeartbeats 1050000 in
/-- Harmonically normalize a moving opposite pair's difference, without
any convergence assumption on the ratio of its two source weights. -/
theorem harmonic_opposite_difference_limit {d : Nat}
    (A B : Nat→Fin d→R) (u v : Nat→R) (e : Fin d→R) (c : R)
    (up : ∀ t,0<u t) (vp : ∀ t,0<v t) (cp : 0<c)
    (AL : ∀ j,RealConverges (fun t=>u t*A t j) (e j))
    (BL : ∀ j,RealConverges (fun t=>v t*B t j) (-(c*e j))) :
    ∃ h : Nat→R, (∀ t,0<h t) ∧ (∀ j,RealConverges (fun t=>h t*(A t j-B t j)) (e j)) := by
  let den := fun t=>v t+c*u t
  let h := fun t=>u t*v t/den t
  let η := fun t=>v t/den t
  let θ := fun t=>c*u t/den t
  have dp t : 0<den t := by
    have H := mul_pos cp (up t)
    have J := vp t
    dsimp [den]
    grind only
  have dn t : den t≠0 := by have H:=dp t;grind only
  have inv t : (1/den t)*den t=1 := div_mul_cancel (dn t)
  have so t : 0<1/den t := inverse_positive_of_positive _ (dp t)
  have hm t : h t*den t=u t*v t := div_mul_cancel (dn t)
  have em t : η t*den t=v t := div_mul_cancel (dn t)
  have tm t : θ t*den t=c*u t := div_mul_cancel (dn t)
  have fp t : 0<h t := by
    have M := mul_pos (mul_pos (up t) (vp t)) (so t)
    dsimp [h]
    grind only
  have en t : 0≤η t := by
    have M := mul_pos (vp t) (so t)
    dsimp [η]
    grind only
  have tn t : 0≤θ t := by
    have M := mul_pos (mul_pos cp (up t)) (so t)
    dsimp [θ]
    grind only
  have es t : η t+θ t=1 := by
    have H := em t
    have K := tm t
    have Eq : (η t+θ t)*den t=1*den t := by dsimp [den] at *;grind only
    have J := congrArg (fun x:R=>x*(1/den t)) Eq
    have I := inv t
    grind only
  have e1 t : η t≤1 := by have H:=es t;have J:=tn t;grind only
  have t1 t : θ t≤1 := by have H:=es t;have J:=en t;grind only
  have ehu t : η t*u t=h t := by
    have H := em t
    have E := hm t
    have J := inv t
    have Eq : η t*u t*den t=h t*den t := by grind only
    have H' := congrArg (fun x:R=>x*(1/den t)) Eq
    grind only
  have tvh t : θ t*v t=c*h t := by
    have H := tm t
    have E := hm t
    have J := inv t
    have Eq : θ t*v t*den t=c*h t*den t := by grind only
    have H' := congrArg (fun x:R=>x*(1/den t)) Eq
    grind only
  refine ⟨h,fp,fun j=>?_⟩
  let a := fun t=>u t*A t j-e j
  let b := fun t=>(((-1:R)/c)*(v t*B t j))-e j
  have aL : RealConverges a 0 := by
    have H := limit_sub _ _ _ _ (AL j) (limit_const (e j))
    simpa only [show e j-e j=0 by grind only] using H
  have bL : RealConverges b 0 := by
    have H := limit_mul _ _ _ _ (limit_const ((-1:R)/c)) (BL j)
    have E : ((-1:R)/c)*(-(c*e j))=e j := by
      have U := div_mul_cancel (a:=(-1:R)) (show c≠0 by grind only)
      grind only
    rw [E] at H
    have J := limit_sub _ _ _ _ H (limit_const (e j))
    simpa only [show e j-e j=0 by grind only] using J
  have sumL := limit_add _ _ _ _
    (bounded_weight_times_vanishing η a en e1 aL) (bounded_weight_times_vanishing θ b tn t1 bL)
  rw [AwgnFieldToolkit.zero_add] at sumL
  have H := limit_add _ _ _ _ sumL (limit_const (e j))
  have E : (fun t=>η t*a t+θ t*b t+e j)=(fun t=>h t*(A t j-B t j)) := by
    funext t
    have T := es t
    have P := ehu t
    have Q := tvh t
    have U := div_mul_cancel (a:=(-1:R)) (show c≠0 by grind only)
    dsimp [a,b]
    grind only
  rwa [AwgnFieldToolkit.zero_add,E] at H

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
