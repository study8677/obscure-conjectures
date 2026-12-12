import AWGNThirdBalanceScaleRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem third_boundary_inherited_first_buffer
    (w μ h α θ : Nat→R) (wp : ∀ t,0<w t) (mp : ∀ t,0<μ t) (ap : ∀ t,0<α t)
    (mix : ∀ t,α t/2≤θ t) (L : RealConverges (fun t=>w t/μ t) 0)
    (buf : ∃ N,∀ t,N≤t→1≤w t*h t*α t) :
    ∃ J,∀ t,J≤t→1≤μ t*h t*θ t := by
  obtain ⟨N,H⟩ := buf
  obtain ⟨M,F⟩ := L (1/2) (by grind only)
  refine ⟨N+M,fun t ht=>?_⟩
  have B := H t (by omega)
  have X := (F t (by omega)).1
  have E : (w t/μ t)*μ t=w t := AwgnFieldToolkit.div_mul_cancel (by have H:=mp t;grind only)
  have LT := mul_le_mul_of_nonneg_right (show w t/μ t≤1/2 by grind only) (le_of_lt (mp t))
  rw [E] at LT
  have hh : 0≤h t := by
    by_cases good : 0≤h t
    · exact good
    · have P := mul_pos (mul_pos (wp t) (show 0< -h t by grind only)) (ap t)
      grind only
  have H1 := mul_le_mul_of_nonneg_right LT (AwgnFieldToolkit.mul_nonneg hh (le_of_lt (ap t)))
  have H2 := mul_le_mul_of_nonneg_left (mix t) (AwgnFieldToolkit.mul_nonneg (le_of_lt (mp t)) hh)
  grind only

theorem third_boundary_prior_exterior_correction_small
    (w μ r b : Nat→R) (c : R) (cp : 0<c)
    (wp : ∀ t,0<w t) (mp : ∀ t,0<μ t) (rp : ∀ t,0<r t) (bp : ∀ t,0<b t)
    (L : RealConverges (fun t=>w t/μ t) 0)
    (rL : RealConverges (fun t=>w t*r t/b t) c) :
    RealConverges (fun t=>b t/(μ t*r t)) 0 := by
  have recover := stable_ratio_from_scaled_limits (fun _=>1) (fun t=>w t*r t/b t)
    (fun _=>1) 1 c cp (by simpa only [Lean.Grind.Semiring.one_mul] using limit_const (1:R))
    (by simpa only [Lean.Grind.Semiring.one_mul] using rL) ⟨0,fun t _=>?_⟩
  · have H := limit_mul _ _ _ _ L recover
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : (fun t=>w t/μ t*(1/(w t*r t/b t)))=(fun t=>b t/(μ t*r t)) := by
      funext t
      have A : (w t*r t/b t)*b t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have T:=bp t;grind only)
      have W : (w t/μ t)*μ t=w t := AwgnFieldToolkit.div_mul_cancel (by have T:=mp t;grind only)
      have N : w t*r t/b t≠0 := by intro Z;rw [Z,AwgnFieldToolkit.zero_mul] at A;have S:=mul_pos (wp t) (rp t);grind only
      have I : (1/(w t*r t/b t))*(w t*r t/b t)=1 := AwgnFieldToolkit.div_mul_cancel N
      have J : (b t/(μ t*r t))*(μ t*r t)=b t := AwgnFieldToolkit.div_mul_cancel (by have S:=mul_pos (mp t) (rp t);grind only)
      have S : (w t/μ t*(1/(w t*r t/b t)))*(μ t*r t)=b t := by
        calc
          _=((w t/μ t)*μ t)*r t*(1/(w t*r t/b t)) := by grind only
          _=(w t*r t)*(1/(w t*r t/b t)) := by rw [W]
          _=((1/(w t*r t/b t))*(w t*r t/b t))*b t := by rw [←A];grind only
          _=_ := by rw [I,Lean.Grind.Semiring.one_mul]
      apply AwgnFieldToolkit.le_antisymm <;> apply positive_scale_le_cancel (mul_pos (mp t) (rp t)) <;> grind only
    rwa [E] at H
  · intro Z
    have A : (w t*r t/b t)*b t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have T:=bp t;grind only)
    have P := mul_pos (wp t) (rp t)
    rw [Z,AwgnFieldToolkit.zero_mul] at A
    grind only

theorem relative_half_weight_keeps_small_rate (s w α θ : Nat→R)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (ap : ∀ t,0<α t) (tp : ∀ t,0<θ t)
    (comp : ∀ t,α t/2≤θ t)
    (L : RealConverges (fun t=>s t/(w t*α t)) 0) :
    RealConverges (fun t=>s t/(w t*θ t)) 0 := by
  have L' := limit_mul _ _ _ _ (limit_const (2:R)) L
  rw [AwgnFieldToolkit.mul_zero] at L'
  intro ε ep
  obtain ⟨N,H⟩ := L' ε ep
  refine ⟨N,fun t nt=>?_⟩
  let a := s t/(w t*α t)
  let b := s t/(w t*θ t)
  have A : a*(w t*α t)=s t := AwgnFieldToolkit.div_mul_cancel (by have T:=mul_pos (wp t) (ap t);grind only)
  have B : b*(w t*θ t)=s t := AwgnFieldToolkit.div_mul_cancel (by have T:=mul_pos (wp t) (tp t);grind only)
  have b0 : 0≤b := by
    by_cases H : 0≤b
    · exact H
    · have P:=mul_pos (show 0< -b by grind only) (mul_pos (wp t) (tp t))
      have Q:=s0 t
      grind only
  have Q : b≤2*a := by
    apply positive_scale_le_cancel (mul_pos (wp t) (ap t))
    have U := mul_le_mul_of_nonneg_left (comp t) (AwgnFieldToolkit.mul_nonneg b0 (le_of_lt (wp t)))
    grind only
  have T := (H t nt).1
  change 2*a-0<ε at T
  change b-0<ε ∧ 0-b<ε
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
