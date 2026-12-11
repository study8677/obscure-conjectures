import AWGNNestedOwnedEntryLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2300000 in
/-- An ordered atom pair may be handled at its own calibrated gauges.
The result is already at the final normalized owner radii. -/
theorem nested_owned_sharp_pair_limit
    (s g h η ui uj θi θj a E D : Nat→R) (H C lo hi l u : R)
    (sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (hp : ∀ t,0<h t)
    (ηp : ∀ t,0<η t) (uip : ∀ t,0<ui t) (ujp : ∀ t,0<uj t)
    (ip : ∀ t,0<θi t) (jp : ∀ t,0<θj t) (ap : ∀ t,0<a t)
    (H0 : 0≤H) (C0 : 0≤C) (lop : 0<lo) (hi0 : 0≤hi) (lp : 0<l) (u0 : 0≤u)
    (l1 : ∀ t,lo*η t*g t≤ui t) (u1 : ∀ t,uj t≤hi*η t*h t)
    (l2 : ∀ t,l*a t*ui t≤θi t) (u2 : ∀ t,θj t≤u*a t*uj t)
    (sharp : ∀ t,realAbs (E t)≤H*(s t*s t)*D t)
    (bd : ∀ t,(g t*h t)*D t≤C)
    (room : RealConverges (fun t=>s t/g t) 0) :
    RealConverges (fun t=>realAbs (E t)*(θj t/s t)/(θi t/s t)) 0 := by
  let ρ := fun t=>ui t/s t
  let σ := fun t=>uj t/s t
  have ρp t := (dual_positive_quantities_nonzero _ _ (uip t) (sp t)).2.2.2
  have σp t := (dual_positive_quantities_nonzero _ _ (ujp t) (sp t)).2.2.2
  have sN t : s t≠0 := by have P:=sp t;grind only
  have L t : lo*η t*g t≤ρ t*s t := by
    dsimp [ρ];rw [div_mul_cancel (sN t)];exact l1 t
  have U t : σ t*s t≤hi*η t*h t := by
    dsimp [σ];rw [div_mul_cancel (sN t)];exact u1 t
  have GB t : realAbs (E t)*(g t*h t)≤(H*C)*(s t*s t) := by
    have X:=mul_le_mul_of_nonneg_right (sharp t) (le_of_lt (mul_pos (gp t) (hp t)))
    have Y:=mul_le_mul_of_nonneg_left (bd t) (mul_nonneg H0 (le_of_lt (mul_pos (sp t) (sp t))))
    grind only
  have Z t : realAbs (0:R)*(g t*h t)≤(H*C)*s t := by
    have P := mul_nonneg (mul_nonneg H0 C0) (le_of_lt (sp t))
    unfold realAbs
    split <;> grind only
  have Q := (nested_cross_gram_and_source_vanish E (fun _=>0) s g h ρ σ (fun _=>0) η (H*C) lo hi
    sp gp hp ρp σp (fun _=>AwgnFieldToolkit.le_refl) ηp lop hi0 (mul_nonneg H0 C0) L U
    (fun t=>mul_nonneg (mul_nonneg hi0 (le_of_lt (ηp t))) (le_of_lt (hp t))) GB Z room).1
  exact nested_owned_reference_entry_transfer s ui uj θi θj a E l u
    sp uip ujp ip jp ap lp u0 l2 u2 Q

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
