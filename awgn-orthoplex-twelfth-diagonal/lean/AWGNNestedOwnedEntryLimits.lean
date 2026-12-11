import AWGNNestedFreeEntryLimits
import AWGNScaledOwnerEntryLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left div_mul_cancel)

set_option maxHeartbeats 1800000 in
theorem nested_owned_reference_entry_transfer
    (s ui uj θi θj a E : Nat→R) (lo hi : R)
    (sp : ∀ t,0<s t) (uip : ∀ t,0<ui t) (ujp : ∀ t,0<uj t)
    (ip : ∀ t,0<θi t) (jp : ∀ t,0<θj t) (ap : ∀ t,0<a t)
    (lop : 0<lo) (hi0 : 0≤hi) (low : ∀ t,lo*a t*ui t≤θi t) (high : ∀ t,θj t≤hi*a t*uj t)
    (H : RealConverges (fun t=>realAbs (E t)*(uj t/s t)/(ui t/s t)) 0) :
    RealConverges (fun t=>realAbs (E t)*(θj t/s t)/(θi t/s t)) 0 := by
  have lo' t : lo*a t*(ui t/s t)≤θi t/s t := by
    have sn : s t≠0 := by have J:=sp t;grind only
    have I := div_mul_cancel (a:=ui t) sn
    have J := div_mul_cancel (a:=θi t) sn
    have Q := mul_le_mul_of_nonneg_left (low t) (le_of_lt (inverse_positive_of_positive _ (sp t)))
    grind only
  have hi' t : θj t/s t≤hi*a t*(uj t/s t) := by
    have sn : s t≠0 := by have J:=sp t;grind only
    have I := div_mul_cancel (a:=uj t) sn
    have J := div_mul_cancel (a:=θj t) sn
    have Q := mul_le_mul_of_nonneg_left (high t) (le_of_lt (inverse_positive_of_positive _ (sp t)))
    grind only
  exact comparable_common_scale_ratio_retain_limit (fun t=>realAbs (E t))
    (fun t=>ui t/s t) (fun t=>uj t/s t) (fun t=>θi t/s t) (fun t=>θj t/s t) a lo hi
    (fun t=>(realAbs_bounds _).1)
    (fun t=>(dual_positive_quantities_nonzero _ _ (uip t) (sp t)).2.2.2)
    (fun t=>(dual_positive_quantities_nonzero _ _ (ip t) (sp t)).2.2.2)
    (fun t=>le_of_lt (dual_positive_quantities_nonzero _ _ (ujp t) (sp t)).2.2.2)
    (fun t=>le_of_lt (dual_positive_quantities_nonzero _ _ (jp t) (sp t)).2.2.2)
    ap lop hi0 lo' hi' H

theorem nested_owned_source_reduce_gram (s θi θj X : Nat→R) (sp : ∀ t,0<s t)
    (H : RealConverges (fun t=>realAbs (s t*X t)*(θj t/s t)/(θi t/s t)) 0) :
    RealConverges (fun t=>realAbs (X t)*θj t/(θi t/s t)) 0 := by
  have Eq t : realAbs (s t*X t)*(θj t/s t)/(θi t/s t)=realAbs (X t)*θj t/(θi t/s t) := by
    rw [site_abs_mul_nonnegative _ _ (le_of_lt (sp t))]
    have J := div_mul_cancel (a:=θj t) (show s t≠0 by have P:=sp t;grind only)
    grind only
  simpa only [Eq] using H

theorem nested_owned_same_singleton_gram (s N ρ E : Nat→R) (H : R)
    (sp : ∀ t,0<s t) (ρp : ∀ t,0<ρ t) (es : ∀ t,realAbs (E t)≤H*(s t*s t)*N t*N t)
    (sh : RealConverges (fun t=>s t*N t) 0) :
    RealConverges (fun t=>realAbs (E t)*(ρ t/s t)/(ρ t/s t)) 0 := by
  have P := limit_mul _ _ _ _ sh sh
  rw [AwgnFieldToolkit.zero_mul] at P
  have T := dual_scale_const_limit _ H P
  have Eq t : realAbs (E t)*(ρ t/s t)/(ρ t/s t)=realAbs (E t) := by
    have P := (dual_positive_quantities_nonzero _ _ (ρp t) (sp t)).2.2.2
    have E := div_mul_cancel (a:=1) (show ρ t/s t≠0 by grind only)
    grind only
  simp only [Eq]
  apply scaled_bound_limit_zero _ _ T (fun t=>(realAbs_bounds _).1)
  intro t
  have L := es t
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
