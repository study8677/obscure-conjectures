import AWGNMultiscaleMixedAssembly
import AWGNWeightedBlockExpansion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_sub finSum_scale finSum_swap)

theorem weighted_centroid_deficit_identity {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (α : Fin a→R) (β : Fin b→R)
    (K : R) (hα : finSum α=1) (hβ : finSum β=1) :
    finSum (fun j=>β j*finSum (fun i=>α i*(K-dot (X i) (Y j)))) =
      K-dot (coordinates X α) (coordinates Y β) := by
  have H (j : Fin b) :
      finSum (fun i=>α i*(K-dot (X i) (Y j))) =
          K-finSum (fun i=>α i*dot (X i) (Y j)) := by
    have E : (fun i=>α i*(K-dot (X i) (Y j)))=
        (fun i=>K*α i-α i*dot (X i) (Y j)) := by
      funext i
      grind
    rw [E,finSum_sub,finSum_scale,hα]
    grind
  simp only [H]
  have E : (fun j=>β j*(K-finSum (fun i=>α i*dot (X i) (Y j)))) =
      (fun j=>K*β j-β j*finSum (fun i=>α i*dot (X i) (Y j))) := by
    funext j
    grind
  rw [E,finSum_sub,finSum_scale,hβ]
  have J : (fun j=>β j*finSum (fun i=>α i*dot (X i) (Y j))) =
      (fun j=>finSum (fun i=>α i*β j*(1*dot (X i) (Y j)))) := by
    funext j
    rw [←finSum_scale]
    congr
    funext i
    grind
  rw [J,finSum_swap,weighted_cross_dot_equals_centroid]
  grind

/-- Transfer the finite relative error at a weighted definite constraint to
an ordinary asymptotic zero error without any assumption on negative scales. -/
theorem vanishing_projection_error_from_bounded_projected {U V a b : Nat→R} (K L : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t,0≤b t) (hU : ∀ t,U t≤K)
    (hV : ∃ N,∀ t,N≤t→L≤V t)
    (err : ∀ t,realAbs (U t-V t)≤a t*(K-U t)+b t) :
    RealConverges (fun t=>U t-V t) 0 := by
  obtain ⟨I,hI⟩ := ha (1/2) (by grind)
  obtain ⟨J,hJ⟩ := hb 1 (by grind)
  obtain ⟨N,hN⟩ := hV
  let M := 2*(realAbs K+realAbs L+1)
  have M0 : 0<M := by
    have K0 := (realAbs_bounds K).1
    have L0 := (realAbs_bounds L).1
    dsimp [M]
    grind
  have hD : ∀ t,I+J+N≤t→K-U t≤M := by
    intro t ht
    have i := (hI t (by omega)).1
    have j := (hJ t (by omega)).1
    have n := hN t (by omega)
    have p := (realAbs_bounds (U t-V t)).2.1
    have e := err t
    have w := hU t
    have z := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
      (show a t≤1/2 by grind) (show 0≤K-U t by grind)
    have x := (realAbs_bounds K).2.2
    have y := (realAbs_bounds L).2.1
    dsimp [M]
    grind
  have lim : RealConverges (fun t=>a t*M+b t) 0 := by
    have P := limit_mul a (fun _=>M) 0 M ha (limit_const M)
    have Q := limit_add _ _ _ _ P hb
    have zlim : (0:R)*M+0=0 := by grind
    rwa [zlim] at Q
  intro ε hε
  obtain ⟨A,hA⟩ := lim ε hε
  refine ⟨A+I+J+N,fun t ht=>?_⟩
  have H := hA t (by omega)
  have E := err t
  have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hD t (by omega)) (ha0 t)
  have W := realAbs_bounds (U t-V t)
  have Wb := hb0 t
  constructor <;> grind

/-- Dimensionless form of the weighted error, making vanishing coefficients
explicit without requiring comparable scales from the two source groups. -/
theorem mixed_profile_budget_limit (U V a b r f : Nat→R) (K L : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (hr : RealConverges r 0) (hf : RealConverges f 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t,0≤b t)
    (hr0 : ∀ t,0≤r t) (hf0 : ∀ t,0≤f t)
    (hU : ∀ t,U t≤K) (hV : ∃ N,∀ t,N≤t→L≤V t)
    (H : ∀ t,realAbs (U t-V t)≤
      (a t+2*b t*(1+a t))*(K-U t)+f t*(1+2*r t)) :
    RealConverges (fun t=>U t-V t) 0 := by
  let A := fun t=>a t+2*b t*(1+a t)
  let B := fun t=>f t*(1+2*r t)
  have E₁ := limit_add _ _ _ _ (limit_const (1:R)) ha
  have E₂ := limit_mul _ _ _ _ (limit_const (2:R)) hb
  have E₃ := limit_mul _ _ _ _ E₂ E₁
  have E₄ := limit_add _ _ _ _ ha E₃
  have lA : RealConverges A 0 := by
    have en : (0:R)+(2*0)*(1+0)=0 := by grind
    rwa [en] at E₄
  have F₁ := limit_mul _ _ _ _ (limit_const (2:R)) hr
  have F₂ := limit_add _ _ _ _ (limit_const (1:R)) F₁
  have F₃ := limit_mul _ _ _ _ hf F₂
  have lB : RealConverges B 0 := by
    have en : (0:R)*(1+2*0)=0 := by grind
    rwa [en] at F₃
  have nA t : 0≤A t := by
    have G := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show (0:R)≤2 by grind) (hb0 t))
      (show 0≤1+a t by have M:=ha0 t;grind)
    dsimp [A]
    have J := ha0 t
    grind
  have nB t : 0≤B t := by
    have H := hr0 t
    exact AwgnFieldToolkit.mul_nonneg (hf0 t) (show 0≤1+2*r t by grind)
  exact vanishing_projection_error_from_bounded_projected K L lA lB nA nB hU hV H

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
