import AWGNCompactMixedScaleProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps strict_steps_ge_id)
open AwgnFieldProjection (finSum_succ finSum_zero_size)

theorem limit_along_strict_steps (x : Nat→R) (u : R) (h : RealConverges x u)
    (σ : Nat→Nat) (hσ : StrictSteps σ) : RealConverges (fun t=>x (σ t)) u := by
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (strict_steps_ge_id σ hσ t))⟩

theorem divergence_along_strict_steps (x : Nat→R) (h : DivergesPositively x)
    (σ : Nat→Nat) (hσ : StrictSteps σ) : DivergesPositively (fun t=>x (σ t)) := by
  intro M
  obtain ⟨N,H⟩ := h M
  exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (strict_steps_ge_id σ hσ t))⟩

/-- Every signed sequence admits a subsequence with a finite limit, or
strictly positive divergence in one of its two orientations. -/
theorem scalar_signed_trichotomy_subsequence (x : Nat→R) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∃ a,RealConverges (fun t=>x (σ t)) a) ∨
      (DivergesPositively (fun t=>x (σ t)) ∧ ∀ t,0<x (σ t)) ∨
      (DivergesPositively (fun t=> -x (σ t)) ∧ ∀ t,0< -x (σ t))) := by
  let X : Nat→Fin 1→Fin 1→R := fun t _ _=>x t
  obtain ⟨σ,hσ,ω,v,box,wL,vL,mass,divg,finite⟩ := simultaneous_compact_mixed_scale X
  by_cases h : 0<ω 0
  · exact ⟨σ,hσ,Or.inl ⟨v 0 0/ω 0,finite 0 h 0⟩⟩
  have zero : ω 0=0 := by have H:=(box 0).1;grind
  have L := vL 0 0
  have S := divg 0 zero
  have SZ (f : Fin 1→R) : coordSize f=realAbs (f 0) := by
    unfold coordSize
    rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  have A : realAbs (v 0 0)=1 := by
    have M := mass 0
    rw [zero,SZ] at M
    grind
  have vs : v 0 0=1 ∨ v 0 0= -1 := by
    unfold realAbs at A
    split at A <;> grind
  have ww t : 0<compactSiteWeight (X (σ t)) 0 := compact_weight_positive _ _
  rcases vs with vpos|vneg
  · obtain ⟨J,H⟩ := L (1/2) (by grind)
    have sign t (ht : J≤t) : 0<x (σ t) := by
      have G := (H t ht).2
      change v 0 0-compactSiteWeight (X (σ t)) 0*x (σ t)<1/2 at G
      have W := ww t
      by_cases E : 0<x (σ t)
      · exact E
      · have F := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt W) (show 0≤ -x (σ t) by grind)
        grind
    refine ⟨fun t=>σ (t+J),fun t=>?_,Or.inr (Or.inl ⟨?_,fun t=>sign _ (by omega)⟩)⟩
    · simpa only [show t+1+J=t+J+1 by omega] using hσ (t+J)
    · intro M
      obtain ⟨N,B⟩ := S (M+1)
      refine ⟨N,fun t ht=>?_⟩
      have C := B (t+J) (by omega)
      change M+1<1+coordSize (X (σ (t+J)) 0) at C
      rw [SZ] at C
      change M+1<1+realAbs (x (σ (t+J))) at C
      have E := AwgnFieldToolkit.le_of_lt (sign (t+J) (by omega))
      simp only [realAbs,E,ite_true] at C
      grind
  · obtain ⟨J,H⟩ := L (1/2) (by grind)
    have sign t (ht : J≤t) : 0< -x (σ t) := by
      have G := (H t ht).1
      change compactSiteWeight (X (σ t)) 0*x (σ t)-v 0 0<1/2 at G
      have W := ww t
      by_cases E : 0< -x (σ t)
      · exact E
      · have F := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt W) (show 0≤x (σ t) by grind)
        grind
    refine ⟨fun t=>σ (t+J),fun t=>?_,Or.inr (Or.inr ⟨?_,fun t=>sign _ (by omega)⟩)⟩
    · simpa only [show t+1+J=t+J+1 by omega] using hσ (t+J)
    · intro M
      obtain ⟨N,B⟩ := S (M+1)
      refine ⟨N,fun t ht=>?_⟩
      have C := B (t+J) (by omega)
      change M+1<1+coordSize (X (σ (t+J)) 0) at C
      rw [SZ] at C
      change M+1<1+realAbs (x (σ (t+J))) at C
      have E : ¬0≤x (σ (t+J)) := by have W:=sign (t+J) (by omega);grind
      simp only [realAbs,E,ite_false] at C
      grind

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
