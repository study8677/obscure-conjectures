import AWGNScaledOwnerEntryBounds
import AWGNScaledRowAsymptoticReceiver
import AWGNThreeOwnerMassRatioLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem scaled_same_owner_entries_vanish
    (s la ai aj ti tj Ni Nj L P E : Nat→R) (H : R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<la t) (aip : ∀ t,0<ai t) (ajp : ∀ t,0<aj t)
    (tip : ∀ t,0<ti t) (tjp : ∀ t,0<tj t)
    (N0 : ∀ t,0≤Ni t) (N1 : ∀ t,0≤Nj t) (H0 : 0≤H) (L0 : ∀ t,0≤L t)
    (lo : ∀ t,la t*ai t≤2*ti t) (hi : ∀ t,tj t≤2*(la t*aj t))
    (ni : ∀ t,Ni t≤L t*ai t) (np : ∀ t,aj t*Nj t≤P t)
    (est : ∀ t,realAbs (E t)≤H*(s t*s t)*Ni t*Nj t)
    (small : RealConverges (fun t=>s t*s t*L t*P t) 0) :
    RealConverges (fun t=>realAbs (E t)*(tj t/s t)/(ti t/s t)) 0 := by
  have L0' : RealConverges (fun t=>4*H*(s t*s t)*L t*P t) 0 := by
    have lim := dual_scale_const_limit _ (4*H) small
    have eq : (fun t=>4*H*(s t*s t*L t*P t))=(fun t=>4*H*(s t*s t)*L t*P t) := by funext t;grind only
    rwa [eq] at lim
  apply scaled_bound_limit_zero _ _ L0'
  · intro t
    have A := (dual_positive_quantities_nonzero _ _ (tjp t) (sp t)).2.2.2
    have B := (dual_positive_quantities_nonzero _ _ (tip t) (sp t)).2.2.2
    have C := mul_nonneg (mul_nonneg (realAbs_bounds (E t)).1 (le_of_lt A))
      (le_of_lt (inverse_positive_of_positive _ B))
    grind only
  · intro t
    exact scaled_entry_same_owner_group _ _ _ _ _ _ _ _ _ _ _ H
      (sp t) (lp t) (aip t) (ajp t) (tip t) (tjp t) (N0 t) (N1 t) H0 (L0 t)
      (lo t) (hi t) (ni t) (np t) (est t)

theorem scaled_distinct_owner_entries_vanish
    (s la mu ai aj ti tj w u E D : Nat→R) (K d q : R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<la t) (mp : ∀ t,0<mu t) (aip : ∀ t,0<ai t)
    (tip : ∀ t,0<ti t) (tjp : ∀ t,0<tj t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (K0 : 0≤K) (D0 : ∀ t,0≤D t)
    (lo : ∀ t,la t*ai t≤2*ti t) (hi : ∀ t,tj t≤2*(mu t*aj t))
    (est : ∀ t,realAbs (E t)*(ai t*aj t)≤K*(s t*s t)*D t)
    (g : RealConverges (fun t=>w t*u t*D t) d)
    (r : RealConverges (fun t=>w t*(mu t/la t)/u t) q)
    (room : RealConverges (fun t=>s t/(w t*ai t)) 0) :
    RealConverges (fun t=>realAbs (E t)*(tj t/s t)/(ti t/s t)) 0 := by
  let B := fun t=>4*K*(w t*u t*D t)*(w t*(mu t/la t)/u t)*(s t/(w t*ai t))*(s t/(w t*ai t))
  have X := limit_mul _ _ _ _ (limit_const (4*K)) g
  have Y := limit_mul _ _ _ _ X r
  have Z := limit_mul _ _ _ _ (limit_mul _ _ _ _ Y room) room
  simp only [AwgnFieldToolkit.mul_zero] at Z
  apply scaled_bound_limit_zero _ B Z
  · intro t
    have A := (dual_positive_quantities_nonzero _ _ (tjp t) (sp t)).2.2.2
    have B := (dual_positive_quantities_nonzero _ _ (tip t) (sp t)).2.2.2
    have C := mul_nonneg (mul_nonneg (realAbs_bounds (E t)).1 (le_of_lt A))
      (le_of_lt (inverse_positive_of_positive _ B))
    grind only
  · intro t
    exact scaled_entry_distinct_owner_groups _ _ _ _ _ _ _ _ _ K _ _
      (sp t) (lp t) (mp t) (aip t) (tip t) (wp t) (up t) K0 (D0 t)
      (lo t) (hi t) (est t)

theorem scaled_home_to_free_entries_vanish
    (s la ai ti Ni Nj L w E : Nat→R) (H M : R)
    (sp : ∀ t,0<s t) (tip : ∀ t,0<ti t) (wp : ∀ t,0<w t) (lp : ∀ t,0<la t)
    (L0 : ∀ t,0≤L t) (Nj0 : ∀ t,0≤Nj t) (H0 : 0≤H) (nJ : ∀ t,Nj t≤M)
    (lo : ∀ t,la t*ai t≤2*ti t) (ni : ∀ t,Ni t≤L t*ai t)
    (est : ∀ t,realAbs (E t)≤H*(s t*s t)*Ni t*Nj t)
    (small : RealConverges (fun t=>s t*s t*L t) 0)
    (room : RealConverges (fun t=>s t/w t) 0) (mass : RealConverges (fun t=>w t/la t) 0) :
    RealConverges (fun t=>realAbs (E t)/(ti t/s t)) 0 := by
  let B := fun t=>2*H*M*(s t*s t*L t)*(s t/w t)*(w t/la t)
  have H := limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const (2*H*M)) small) room) mass
  simp only [AwgnFieldToolkit.mul_zero] at H
  apply scaled_bound_limit_zero _ B H
  · intro t
    have tp := (dual_positive_quantities_nonzero _ _ (tip t) (sp t)).2.2.2
    have P := mul_nonneg (realAbs_bounds (E t)).1 (le_of_lt (inverse_positive_of_positive _ tp))
    grind only
  · intro t
    have J := scaled_entry_home_to_free_bound _ _ _ _ _ _ _ _ _ _
      (sp t) (tip t) (wp t) (lp t) (L0 t) (Nj0 t) H0 (lo t) (ni t) (est t)
    have P := mul_nonneg (mul_nonneg (le_of_lt (mul_pos (sp t) (sp t))) (L0 t))
      (mul_nonneg
        (le_of_lt ((dual_positive_quantities_nonzero _ _ (sp t) (wp t)).2.2.2))
        (le_of_lt ((dual_positive_quantities_nonzero _ _ (wp t) (lp t)).2.2.2)))
    have L := mul_le_mul_of_nonneg_right (nJ t) (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) H0) P)
    dsimp [B]
    grind only

theorem scaled_free_to_home_entries_vanish
    (s tj Ni Nj E : Nat→R) (H M : R)
    (sp : ∀ t,0<s t) (tj0 : ∀ t,0≤tj t) (tj1 : ∀ t,tj t≤1)
    (Ni0 : ∀ t,0≤Ni t) (Nj0 : ∀ t,0≤Nj t) (H0 : 0≤H) (nI : ∀ t,Ni t≤M)
    (est : ∀ t,realAbs (E t)≤H*(s t*s t)*Ni t*Nj t)
    (small : RealConverges (fun t=>s t*Nj t) 0) :
    RealConverges (fun t=>realAbs (E t)*(tj t/s t)) 0 := by
  have L := dual_scale_const_limit _ (H*M) small
  apply scaled_bound_limit_zero _ _ L
  · intro t
    have C := mul_nonneg (tj0 t) (le_of_lt (inverse_positive_of_positive _ (sp t)))
    have D := mul_nonneg (realAbs_bounds (E t)).1 C
    grind only
  · intro t
    have J := scaled_entry_free_to_home_bound (s t) (tj t) (Nj t) (Ni t) H (E t) (sp t) (tj0 t) (tj1 t) (Ni0 t) (Nj0 t) H0 (est t)
    have C := mul_le_mul_of_nonneg_right (nI t) (mul_nonneg H0 (mul_nonneg (le_of_lt (sp t)) (Nj0 t)))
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
