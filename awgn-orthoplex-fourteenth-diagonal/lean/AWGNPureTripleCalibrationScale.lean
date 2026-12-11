import AWGNNestedGaugeRatioRoom
import AWGNEighthPairSingletonNormalConsequences
import AWGNFiniteEnergyEmbedding
import AWGNRegularReblendPriorRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 12000000 in
theorem pure_merge_calibration_block_comparison (w m u α θ : Nat→R)
    (wp : ∀ t,0<w t) (_mp : ∀ t,0<m t) (up : ∀ t,0<u t) (ap : ∀ t,0<α t) (_tp : ∀ t,0<θ t)
    (box : ∀ t,m t*α t≤2*θ t) (r : R) (rp : 0<r)
    (ratio : RealConverges (fun t=>w t*m t/u t) r) :
    ∃ C:R,0<C ∧ ∃ N,∀ t,N≤t→u t*α t≤C*(w t*θ t) := by
  have r2 : 0<r/2 := (dual_positive_quantities_nonzero _ _ rp (show (0:R)<2 by grind only)).2.2.2
  have eq : r+ -(r/2)=r/2 := by
    have H := div_mul_cancel (a:=r) (show (2:R)≠0 by grind only)
    grind only
  have LL : RealConverges (fun t=>w t*m t/u t+ -(r/2)) (r/2) := by
    simpa only [eq] using (limit_add _ _ _ _ ratio (limit_const (-(r/2))))
  obtain ⟨N,bd⟩ := limit_strict_positive_eventually LL r2
  refine ⟨2/(r/2),(dual_positive_quantities_nonzero _ _ (show (0:R)<2 by grind only) r2).2.2.2,N,fun t ht=>?_⟩
  have B := bd t ht
  have D := div_mul_cancel (a:=w t*m t) (show u t≠0 by have H:=up t;grind only)
  have H := mul_le_mul_of_nonneg_right (show r/2≤w t*m t/u t by grind only) (le_of_lt (up t))
  have I := mul_le_mul_of_nonneg_right H (le_of_lt (ap t))
  have J := mul_le_mul_of_nonneg_left (box t) (le_of_lt (wp t))
  have cmp : (r/2)*(u t*α t)≤2*(w t*θ t) := by grind only
  have Q := mul_le_mul_of_nonneg_left cmp (le_of_lt (inverse_positive_of_positive _ r2))
  have V := div_mul_cancel (a:=(1:R)) (show r/2≠0 by grind only)
  grind only

set_option maxHeartbeats 6000000 in
theorem pure_merge_calibration_block_rooms (s a b c : Nat→R)
    (sp : ∀ t,0≤s t) (ap : ∀ t,0<a t) (bp : ∀ t,0<b t)
    (C : R) (C0 : 0≤C) (N : Nat)
    (cmp : ∀ t,N≤t→a t≤C*b t)
    (sr : RealConverges (fun t=>s t/a t) 0)
    (cr : ∃ M:R,0≤M ∧ ∃ J,∀ t,J≤t→realAbs (c t/a t)≤M) :
    RealConverges (fun t=>s t/b t) 0 ∧
      (∃ M:R,0≤M ∧ ∃ J,∀ t,J≤t→realAbs (c t/b t)≤M) := by
  constructor
  · apply convergence_from_common_tail _ _ N
    exact nested_room_from_pointwise_comparison (fun t=>s (t+N)) (fun t=>a (t+N)) (fun t=>b (t+N))
      C (fun _=>sp _) (fun _=>ap _) (fun _=>bp _) C0
      (fun t=>cmp (t+N) (by omega)) (convergence_after_common_tail _ _ sr N)
  · obtain ⟨M,M0,J,bd⟩ := cr
    have Abs (x y : R) (yp : 0<y) : realAbs (x/y)=realAbs x/y := by
      have e : x/y=(1/y)*x := by grind only
      rw [e,site_abs_mul_nonnegative _ _ (le_of_lt (inverse_positive_of_positive _ yp))]
      grind only
    refine ⟨C*M,mul_nonneg C0 M0,N+J,fun t ht=>?_⟩
    have P := cmp t (by omega)
    have H := bd t (by omega)
    rw [Abs _ _ (ap t)] at H
    rw [Abs _ _ (bp t)]
    have I := div_mul_cancel (a:=realAbs (c t)) (show a t≠0 by have h:=ap t;grind only)
    have J := div_mul_cancel (a:=realAbs (c t)) (show b t≠0 by have h:=bp t;grind only)
    have O := mul_le_mul_of_nonneg_right H (le_of_lt (ap t))
    have T := mul_le_mul_of_nonneg_left P M0
    apply positive_scale_le_cancel (bp t)
    grind only

set_option maxHeartbeats 5500000 in
theorem pure_merge_sparse_calibration_room {h : Nat}
    (r : Nat→Fin h→R) (f x : Nat→R) (xp : ∀ t,0<x t)
    (small : RealConverges (fun t=>f t/x t) 0)
    (choice : ∀ t i,r t i=0 ∨ r t i=x t ∨ r t i=f t) :
    ∀ i,∃ M:R,0≤M ∧ ∃ J,∀ t,J≤t→realAbs (r t i/x t)≤M := by
  intro i
  obtain ⟨N,hn⟩ := small 1 (by grind only)
  refine ⟨1,by grind only,N,fun t ht=>?_⟩
  have pos:=xp t
  rcases choice t i with h|h|h
  · rw [h]
    have e : (0:R)/x t=0 := by grind only
    rw [e]
    unfold realAbs
    split <;> grind only
  · rw [h]
    have e : x t/x t=1 := by
      have D := div_mul_cancel (a:=(1:R)) (show x t≠0 by grind only)
      grind only
    rw [e]
    unfold realAbs
    split <;> grind only
  · rw [h]
    have d := hn t ht
    change (f t/x t-0<1 ∧ 0-f t/x t<1) at d
    unfold realAbs
    split <;> grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
