import AWGNWeightedDeficitRowBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt le_trans)

/-- Per-edge size bound with independent scales. A common normalization
in the weights cancels, and only the receiver row's scale enters. -/
theorem weighted_deficit_compare_squared_inverse
    (s D v u x y M C : R)
    (D0 : 0≤D) (vp : 0<v) (up : 0<u) (xp : 0<x) (yp : 0<y)
    (_M0 : 0≤M) (C0 : 0≤C)
    (cap : u*v*D≤M) (weights : y*u≤C*x*v) :
    0≤s*s*D*y/x ∧ s*s*D*y/x≤(s/u)*(s/u)*M*C := by
  let f := s/u
  let X := s*s*D*y/x
  have sx : X*x=s*s*D*y := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have fs : f*u=s := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have f2 : 0≤f*f := by
    by_cases h : 0≤f
    · exact mul_nonneg h h
    · have P := mul_nonneg (show 0≤ -f by grind only) (show 0≤ -f by grind only)
      grind only
  have s2 : 0≤s*s := by rw [←fs];have U := mul_nonneg f2 (mul_nonneg (le_of_lt up) (le_of_lt up));grind only
  have X0 : 0≤X := by
    by_cases h : 0≤X
    · exact h
    · have P := mul_pos (show 0< -X by grind only) xp
      have Q := mul_nonneg (mul_nonneg s2 D0) (le_of_lt yp)
      grind only
  constructor
  · exact X0
  · apply positive_scale_le_cancel (mul_pos (mul_pos xp up) vp)
    have h2 := mul_le_mul_of_nonneg_right cap
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg f2 C0) (le_of_lt xp)) (le_of_lt up)) (le_of_lt vp))
    have a : (x*u*v)*X=(f*f*D*(u*u))*((y*u)*v) := by
      calc
        _=(X*x)*u*v := by grind only
        _=s*s*D*y*u*v := by rw [sx]
        _=_ := by rw [←fs];grind only
    have b : (f*f*D*(u*u))*((y*u)*v)≤(f*f*D*(u*u))*((C*x*v)*v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right weights (le_of_lt vp))
         (mul_nonneg (mul_nonneg f2 D0) (mul_nonneg (le_of_lt up) (le_of_lt up)))
    have c : (f*f*D*(u*u))*((C*x*v)*v)≤(x*u*v)*(f*f*M*C) := by
      calc
        _=(u*v*D)*(f*f*C*x*u*v) := by grind only
        _≤M*(f*f*C*x*u*v) := h2
        _=_ := by grind only
    exact AwgnFieldToolkit.le_trans (by rw [a];exact b) c

theorem weighted_deficit_rate_from_scaled_cap
    (s D u v x y : Nat→R) (B C : R) (B0 : 0≤B) (C0 : 0≤C)
    (D0 : ∀ t,0≤D t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (xp : ∀ t,0<x t) (yp : ∀ t,0<y t)
    (h : RealConverges (fun t=>s t/u t) 0)
    (caps : ∃ N,∀ t,N≤t→u t*v t*D t≤B ∧ y t*u t≤C*x t*v t) :
    RealConverges (fun t=>s t*s t*D t*y t/x t) 0 := by
  let f := fun t=>s t/u t
  have L := limit_mul _ _ _ _ h h
  rw [AwgnFieldToolkit.zero_mul] at L
  have RL := limit_mul _ _ _ _ (limit_mul _ _ _ _ L (limit_const B)) (limit_const C)
  rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at RL
  intro ε ep
  obtain ⟨N,H⟩ := caps
  obtain ⟨J,JH⟩ := RL ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have P := H t (by omega)
  have bound := weighted_deficit_compare_squared_inverse (s t) (D t) (v t) (u t) (x t) (y t)
    B C (D0 t) (vp t) (up t) (xp t) (yp t) B0 C0 P.1 P.2
  have top := (JH t (by omega)).1
  constructor <;> grind only

/-- Bounded positive comparisons of the owner weights to their own
scale imply the needed row ratio, independently of their common
normalization (which may itself diverge). -/
theorem weighted_deficit_rate_from_comparability
    (s D u v x y normalizer : Nat→R) (B lo hi : R) (B0 : 0≤B) (loP : 0<lo) (hiP : 0<hi)
    (D0 : ∀ t,0≤D t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (xp : ∀ t,0<x t) (yp : ∀ t,0<y t) (lp : ∀ t,0<normalizer t)
    (h : RealConverges (fun t=>s t/u t) 0)
    (caps : ∃ N,∀ t,N≤t→u t*v t*D t≤B ∧ lo*u t≤normalizer t*x t ∧ normalizer t*y t≤hi*v t) :
    RealConverges (fun t=>s t*s t*D t*y t/x t) 0 := by
  let C := hi/lo
  have cp : 0<C := by
    have POS := inverse_positive_of_positive _ loP
    have J := mul_pos hiP POS
    dsimp [C]
    grind only
  have C_eq : C*lo=hi := AwgnFieldToolkit.div_mul_cancel (by grind only)
  apply weighted_deficit_rate_from_scaled_cap s D u v x y B C B0 (le_of_lt cp) D0 up vp xp yp h
  obtain ⟨N,H⟩ := caps
  refine ⟨N,fun t ht=>⟨(H t ht).1,?_⟩⟩
  have A := mul_le_mul_of_nonneg_right (H t ht).2.2 (le_of_lt (up t))
  have F := mul_le_mul_of_nonneg_right (H t ht).2.1 (mul_nonneg (le_of_lt cp) (le_of_lt (vp t)))
  apply positive_scale_le_cancel (lp t)
  calc
    _=(normalizer t*y t)*u t := by grind only
    _≤(hi*v t)*u t := A
    _=(lo*u t)*(C*v t) := by calc
      _=(C*lo)*v t*u t := by rw [C_eq]
      _=_ := by grind only
    _≤(normalizer t*x t)*(C*v t) := F
    _=_ := by grind only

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
