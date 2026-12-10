import AWGNProxyWeightedReceiverLoad
import AWGNPhysicalVirtualOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel le_trans)

private theorem virtual_entry_square (a s g h u v η c lo hi : R)
    (a0 : 0≤a) (sp : 0<s) (gp : 0<g) (hp : 0<h) (up : 0<u) (ηp : 0<η)
    (lp : 0<lo) (h0 : 0≤hi) (c0 : 0≤c)
    (H : a*(g*h)≤c*(s*s))
    (L : lo*η*g≤u*s) (U : v*s≤hi*η*h) :
    a*v/u≤(c*hi/lo)*((s/g)*(s/g)) := by
  let q := s/g
  let r := c*hi/lo
  let x := a*v/u
  have qs : q*g=s := div_mul_cancel (by grind only)
  have rr : r*lo=c*hi := div_mul_cancel (by grind only)
  have xx : x*u=a*v := div_mul_cancel (by grind only)
  have q0 : 0≤q := le_of_lt (dual_positive_quantities_nonzero _ _ sp gp).2.2.2
  have r0 : 0≤r := by
    have P := mul_nonneg (mul_nonneg c0 h0) (le_of_lt (inverse_positive_of_positive _ lp))
    dsimp [r];grind only
  have s0 := le_of_lt sp
  have e0 := le_of_lt ηp
  have g0 := le_of_lt gp
  have h0' := le_of_lt hp
  have W := mul_le_mul_of_nonneg_right H (mul_nonneg h0 e0)
  have B := mul_le_mul_of_nonneg_left L (mul_nonneg r0 (mul_nonneg q0 q0))
  have Eg : (q*q)*(g*g)=s*s := by
    calc
      _ = (q*g)*(q*g) := by grind only
      _ = _ := by rw [qs]
  have mid : ((x*u)*s)*g≤(r*(q*q))*(u*s)*g := by
    calc
      _ = (v*s)*(a*g) := by rw [xx];grind only
      _ ≤ (hi*η*h)*(a*g) := by
        exact mul_le_mul_of_nonneg_right U (mul_nonneg a0 g0)
      _ = (a*(g*h))*(hi*η) := by grind only
      _ ≤ (c*(s*s))*(hi*η) := W
      _ = ((r*lo)*η)*((q*q)*(g*g)) := by rw [rr,Eg];grind only
      _ = ((r*(q*q))*(lo*η*g))*g := by grind only
      _ ≤ _ := mul_le_mul_of_nonneg_right B g0
  change x≤r*(q*q)
  apply positive_scale_le_cancel (mul_pos (mul_pos up sp) gp)
  grind only

/-- Cross-block entries use the source/receiver scale ratio, and the result
depends only on the row's own small parameter. -/
theorem virtual_cross_gram_entry (a s g h ρ σ η C lo hi : R)
    (a0 : 0≤a) (sp : 0<s) (gp : 0<g) (hp : 0<h) (ρp : 0<ρ) (ηp : 0<η)
    (lp : 0<lo) (h0 : 0≤hi) (C0 : 0≤C)
    (bound : a*(g*h)≤C*(s*s))
    (L : lo*η*g≤ρ*s) (U : σ*s≤hi*η*h) :
    a*σ/ρ≤(C*hi/lo)*((s/g)*(s/g)) :=
  virtual_entry_square _ _ _ _ _ _ _ _ _ _ a0 sp gp hp ρp ηp lp h0 C0 bound L U

/-- The same row bound holds for forcing by a live atom with physical mass
m. This version does not require that an inactive row carry a physical mass. -/
theorem virtual_cross_source_entry (a s g h ρ m η C lo hi : R)
    (a0 : 0≤a) (sp : 0<s) (gp : 0<g) (hp : 0<h) (ρp : 0<ρ) (ηp : 0<η)
    (lp : 0<lo) (h0 : 0≤hi) (C0 : 0≤C)
    (bound : a*(g*h)≤C*s)
    (L : lo*η*g≤ρ*s) (U : m≤hi*η*h) :
    m*a/ρ≤(C*hi/lo)*((s/g)*(s/g)) := by
  have z := virtual_entry_square (a*s) s g h ρ (m/s) η C lo hi
    (mul_nonneg a0 (le_of_lt sp)) sp gp hp ρp ηp lp h0 C0
    (by have H:=mul_le_mul_of_nonneg_right bound (le_of_lt sp);grind only) L
    (by rwa [div_mul_cancel (show s≠0 by grind only)])
  have E : a*s*(m/s)=m*a := by
    have H := div_mul_cancel (a:=m) (show s≠0 by grind only)
    grind only
  rwa [E] at z

theorem virtual_scale_square_vanishes
    (s g : Nat→R) (C : R) (l : RealConverges (fun t=>s t/g t) 0) :
    RealConverges (fun t=>C*((s t/g t)*(s t/g t))) 0 := by
  have H := limit_mul _ _ _ _ l l
  rw [AwgnFieldToolkit.zero_mul] at H
  exact dual_scale_const_limit _ _ H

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
