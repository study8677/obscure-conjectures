import AWGNNestedFreeBlendScale
import AWGNNestedComparableScaleTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1800000 in
theorem nested_free_owned_ratio_vanish
    (s m v a L N E θ : Nat→R) (H : R)
    (sp : ∀ t,0<s t) (_mp : ∀ t,0<m t) (vp : ∀ t,0<v t)
    (_ap : ∀ t,0<a t) (θp : ∀ t,0<θ t) (L0 : ∀ t,0≤L t) (H0 : 0≤H)
    (lo : ∀ t,v t*a t≤2*m t*θ t) (NL : ∀ t,N t≤L t*a t)
    (EL : ∀ t,realAbs (E t)≤H*(s t*s t)*N t)
    (Ls : RealConverges (fun t=>s t*s t*L t) 0)
    (room : RealConverges (fun t=>s t*m t/v t) 0) :
    RealConverges (fun t=>realAbs (E t)/(θ t/s t)) 0 := by
  have P := limit_mul _ _ _ _ Ls room
  rw [AwgnFieldToolkit.zero_mul] at P
  have T := dual_scale_const_limit _ (2*H) P
  apply scaled_bound_limit_zero _ _ T
  · exact fun t=>frame_div_nonnegative _ _ (realAbs_bounds _).1
      (dual_positive_quantities_nonzero _ _ (θp t) (sp t)).2.2.2
  intro t
  have vp0 := le_of_lt (vp t)
  have sp0 := le_of_lt (sp t)
  have thp := (dual_positive_quantities_nonzero _ _ (θp t) (sp t)).2.2.2
  let F := realAbs (E t)
  let W := 2*H*((s t*s t*L t)*(s t*m t/v t))
  have Sn : s t≠0 := by have P:=sp t;grind only
  have Vn : v t≠0 := by have P:=vp t;grind only
  have J := div_mul_cancel (a:=θ t) Sn
  have K := div_mul_cancel (a:=s t*m t) Vn
  have M := div_mul_cancel (a:=F) (show θ t/s t≠0 by grind only)
  have q0 := mul_nonneg H0 (mul_nonneg sp0 sp0)
  have Q := AwgnFieldToolkit.le_trans (EL t) (mul_le_mul_of_nonneg_left (NL t) q0)
  have R1 := mul_le_mul_of_nonneg_right Q (le_of_lt (mul_pos (sp t) (vp t)))
  have R2 := mul_le_mul_of_nonneg_left (lo t) (mul_nonneg H0 (mul_nonneg (mul_nonneg sp0 sp0) (L0 t)))
  change F/(θ t/s t)≤W
  apply positive_scale_le_cancel (mul_pos thp (mul_pos (sp t) (vp t)))
  calc
    _ = F*(s t*v t) := by grind only
    _ ≤ (H*(s t*s t)*(L t*a t))*(s t*v t) := R1
    _ = (H*(s t*s t*L t))*(v t*a t)*s t := by grind only
    _ ≤ (H*(s t*s t*L t))*(2*m t*θ t)*s t :=
      mul_le_mul_of_nonneg_right R2 sp0
    _ = ((θ t/s t)*(s t*v t))*W := by dsimp [W];grind only

set_option maxHeartbeats 1500000 in
theorem nested_final_mass_normalization_bounds
    (v va m M : R) (vp : 0<v) (mp : 0<m) (Mp : 0<M)
    (a : v≤2*va ∧ va≤2*v)
    (b : m≤2*M ∧ M≤2*m) :
    (1/4:R)*(1/m)*v≤va/M ∧ va/M≤4*(1/m)*v := by
  have v0 := le_of_lt vp
  have η := (dual_positive_quantities_nonzero _ _ (show (0:R)<1 by grind only) mp).2.2.2
  have η0 := le_of_lt η
  have mn : m≠0 := by grind only
  have Mn : M≠0 := by grind only
  have u := div_mul_cancel (a:=1) mn
  have eq := div_mul_cancel (a:=va) Mn
  have f1 : 0≤(1/4:R)*(1/m)*v := mul_nonneg (mul_nonneg (by grind only) η0) v0
  have f2 : 0≤4*(1/m)*v := mul_nonneg (mul_nonneg (by grind only) η0) v0
  constructor
  · apply positive_scale_le_cancel Mp
    have L := mul_le_mul_of_nonneg_left b.2 f1
    calc
      M*((1/4:R)*(1/m)*v) ≤ ((1/4:R)*(1/m)*v)*(2*m) := by grind only
      _ = (1/2:R)*v := by grind only
      _ ≤ M*(va/M) := by
        have L := mul_le_mul_of_nonneg_left a.1 (show (0:R)≤1/2 by grind only)
        grind only
  · apply positive_scale_le_cancel Mp
    have L := mul_le_mul_of_nonneg_left b.1 f2
    calc
      M*(va/M) ≤ 2*v := by grind only
      _ = (4*(1/m)*v)*m*(1/2:R) := by grind only
      _ ≤ M*(4*(1/m)*v) := by
        have Q := mul_le_mul_of_nonneg_right L (show (0:R)≤1/2 by grind only)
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
