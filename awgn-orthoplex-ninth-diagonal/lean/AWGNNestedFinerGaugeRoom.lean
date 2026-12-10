import AWGNNestedPairSingletonPositiveWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

theorem nested_room_refine_by_finer_gauge
    (δ g κ a : Nat→R) (gp : ∀ t,0<g t) (kp : ∀ t,0<κ t) (ap : ∀ t,0<a t)
    (L : RealConverges (fun t=>g t/κ t) 0)
    (bound : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→0≤δ t/(g t*a t) ∧ δ t/(g t*a t)≤B) :
    RealConverges (fun t=>δ t/(κ t*a t)) 0 ∧
    (∃ N,∀ t,N≤t→0≤δ t/(κ t*a t) ∧ δ t/(κ t*a t)≤2) := by
  obtain ⟨B,B0,N,BN⟩ := bound
  have Eq t : (g t/κ t)*(δ t/(g t*a t))=δ t/(κ t*a t) := by
    have ga := mul_pos (gp t) (ap t)
    have ka := mul_pos (kp t) (ap t)
    have q := div_mul_cancel (a:=g t) (show κ t≠0 by have H:=kp t;grind only)
    have b := div_mul_cancel (a:=δ t) (show g t*a t≠0 by grind only)
    have c := div_mul_cancel (a:=δ t) (show κ t*a t≠0 by grind only)
    have K := div_mul_cancel (a:=1) (show κ t*a t≠0 by grind only)
    have T := congrArg (fun x:R=>x*(1/(κ t*a t))) (show
      ((g t/κ t)*(δ t/(g t*a t)))*(κ t*a t)=(δ t/(κ t*a t))*(κ t*a t) by grind only)
    grind only
  have F := vanishing_times_eventually_bounded_nonnegative _ _ (B+1) (by grind only) L ⟨N,fun t ht=>⟨(BN t ht).1,by have K:=(BN t ht).2;grind only⟩⟩
  have LL : RealConverges (fun t=>δ t/(κ t*a t)) 0 := by simpa only [Eq] using F
  obtain ⟨J,H⟩ := LL 2 (by grind only)
  refine ⟨LL,⟨J+N,fun t ht=>?_⟩⟩
  have p := (dual_positive_quantities_nonzero _ _ (gp t) (kp t)).2.2.2
  have K := mul_nonneg (le_of_lt p) (BN t (by omega)).1
  rw [Eq] at K
  have H := (H t (by omega)).1
  exact ⟨K,by grind only⟩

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
