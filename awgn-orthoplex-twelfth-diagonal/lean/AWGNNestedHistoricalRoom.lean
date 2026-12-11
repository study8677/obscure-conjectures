import AWGNNestedFinerGaugeRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1200000 in
theorem nested_old_pair_room_rebase
    (w lam δ α Θ : Nat→R) (wp : ∀ t,0<w t) (lp : ∀ t,0<lam t)
    (ap : ∀ t,0<α t) (tp : ∀ t,0<Θ t)
    (cmp : ∀ t,lam t*α t≤2*Θ t)
    (room : ∃ N,∀ t,N≤t→0≤δ t/(w t*α t) ∧ δ t/(w t*α t)≤2) :
    ∃ H:R,0≤H ∧ ∃ N,∀ t,N≤t→0≤δ t/((w t/lam t)*Θ t) ∧ δ t/((w t/lam t)*Θ t)≤H := by
  obtain ⟨N,H⟩ := room
  refine ⟨4,by grind only,N,fun t nt=>?_⟩
  let g := w t/lam t
  have g0 := (dual_positive_quantities_nonzero _ _ (wp t) (lp t)).2.2.2
  have T := mul_pos g0 (tp t)
  have W := mul_pos (wp t) (ap t)
  have P := mul_le_mul_of_nonneg_right (H t nt).2 (le_of_lt W)
  have P0 := mul_nonneg (H t nt).1 (le_of_lt W)
  have Γ := div_mul_cancel (a:=δ t) (show w t*α t≠0 by grind only)
  rw [Γ] at P P0
  have M := mul_le_mul_of_nonneg_right (cmp t) (le_of_lt g0)
  have G : g*lam t=w t := div_mul_cancel (by have H:=lp t;grind only)
  have E := div_mul_cancel (a:=δ t) (show g*Θ t≠0 by grind only)
  have E' : (g*Θ t)*(δ t/(g*Θ t))=δ t := by grind only
  have M' := mul_le_mul_of_nonneg_right M (show (0:R)≤2 by grind only)
  change 0≤δ t/(g*Θ t) ∧ δ t/(g*Θ t)≤4
  constructor
  · apply positive_scale_le_cancel T
    rw [E']
    grind only
  · apply positive_scale_le_cancel T
    rw [E']
    calc
      _ ≤ 2*(w t*α t) := P
      _ = (lam t*α t*g)*2 := by grind only
      _ ≤ (2*Θ t*g)*2 := M'
      _ = _ := by grind only

set_option maxHeartbeats 1200000 in
theorem nested_old_singleton_room_rebase (g μ z : Nat→R) (c : R)
    (gp : ∀ t,0<g t) (mp : ∀ t,0<μ t) (zp : ∀ t,0<z t) (cp : 0<c)
    (L : RealConverges (fun t=>g t*μ t/z t) c) :
    ∃ H:R,0≤H ∧ ∃ N,∀ t,N≤t→0≤z t/(g t*μ t) ∧ z t/(g t*μ t)≤H := by
  let f := fun t=>g t*μ t/z t
  have I := convergent_inverse_of_positive_limit f c cp L
  have E : (fun t=>1/f t)=(fun t=>z t/(g t*μ t)) := by
    funext t
    have G := mul_pos (gp t) (mp t)
    have P := (dual_positive_quantities_nonzero _ _ G (zp t)).2.2.2
    have F : 0<f t := P
    have U := div_mul_cancel (a:=1) (show f t≠0 by grind only)
    have B := div_mul_cancel (a:=f t) (show f t≠0 by grind only)
    have C := div_mul_cancel (a:=g t*μ t) (show z t≠0 by have H:=zp t;grind only)
    have D := div_mul_cancel (a:=z t) (show g t*μ t≠0 by grind only)
    have V := div_mul_cancel (a:=1) (show z t≠0 by have H:=zp t;grind only)
    have X : (z t/(g t*μ t))*f t=1 := by dsimp only [f] at *;grind only
    have Y := congrArg (fun x:R=>x*(1/f t)) X
    grind only
  rw [E] at I
  obtain ⟨N,H⟩ := I 1 (by grind only)
  have ep := inverse_positive_of_positive _ cp
  refine ⟨1/c+1,by grind only,N,fun t ht=>?_⟩
  have V := (H t ht).1
  have P := (dual_positive_quantities_nonzero _ _ (zp t) (mul_pos (gp t) (mp t))).2.2.2
  exact ⟨le_of_lt P,by grind only⟩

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
