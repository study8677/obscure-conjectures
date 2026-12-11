import AWGNInactiveUnitCoefficientLimit
import AWGNCoupledPhysicalOwnerScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 4000000 in
theorem physical_inactive_unit_coefficients_of_small_deficits {n a k d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (Y : Nat→Fin k→Fin d→R)
    (A : Fin n→Option (Fin a)) (B : Fin n→Option (Fin k))
    (θ : Nat→Fin a→R) (b : Nat→Fin n→R) (s eps : Nat→R) (K C : R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (e0 : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (C0 : 0≤C) (bp : ∀ t i,0<b t i) (bl : ∀ i,RealConverges (fun t=>s t/b t i) 0)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (cap : ∀ t i j,dot (Z t i) (Y t j)≤K)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(1/b t i)*(1/b t j))
    (axisB : ∀ t i p j,B i=some p→realAbs (dot (W t i) (Z t j))≤C*s t*(K-dot (Z t j) (Y t p)))
    (cross : ∀ t i j p q,B i=some p→B j=none→A j=some q→
      realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(K-dot (Z t q) (Y t p)))
    (freeN : ∀ t i,B i=none→A i=none→1/b t i≤C) :
    let U := fun t=>coordinates (Z t) (θ t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ j,RealConverges (fun t=>s t*(K-dot (U t) (Y t j))) 0) →
    (∀ t i j,B i=none→A i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,B i=none→A i=none→realAbs (x t i)≤eps t) →
    ∀ i,(B i).isSome=true→RealConverges (fun t=>realAbs (x t i)) 0 := by
  intro U x gap ownx freex
  let E := fun t=>axisDefect (W t)
  let dead := fun i=>(B i).isSome
  let rhs := fun t i=>dot (U t) (W t i)
  have defSum t j : K-dot (U t) (Y t j)=finSum (fun i=>θ t i*(K-dot (Z t i) (Y t j))) := by
    rw [dot_comm (U t)]
    dsimp only [U]
    rw [AwgnFieldProjection.dot_coordinates]
    have X : (fun i=>θ t i*(K-dot (Z t i) (Y t j)))=
        (fun i=>K*θ t i-θ t i*dot (Y t j) (Z t i)) := by
      funext i;rw [dot_comm (Y t j)];grind only
    rw [X,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,θ1]
    grind only
  have d0 t i j : 0≤θ t i*(K-dot (Z t i) (Y t j)) :=
    mul_nonneg (θ0 t i) (by have H:=cap t i j;grind only)
  have one t i j : θ t i*(K-dot (Z t i) (Y t j))≤K-dot (U t) (Y t j) := by
    rw [defSum]
    exact nonnegative_finSum_term_le _ (fun i=>d0 t i j) i
  have rhsL i (I : dead i=true) : RealConverges (fun t=>realAbs (rhs t i)) 0 := by
    cases O:B i with
    | none => simp only [dead,O,Option.isSome_none,Bool.false_eq_true] at I
    | some j =>
      have L := dual_scale_const_limit _ C (gap j)
      apply scaled_bound_limit_zero _ _ L (fun t=>(realAbs_bounds _).1)
      intro t
      have G := abs_sum_of_caps (fun l=>θ t l*dot (W t i) (Z t l))
        (fun l=>(C*s t)*(θ t l*(K-dot (Z t l) (Y t j)))) (fun l=>by
          have J := mul_le_mul_of_nonneg_left (axisB t i j l O) (θ0 t l)
          rw [site_abs_mul_nonnegative _ _ (θ0 t l)]
          exact le_trans J (by grind only))
      rw [AwgnFieldProjection.finSum_scale,←defSum,←AwgnFieldProjection.dot_coordinates] at G
      rw [dot_comm (W t i)] at G
      exact le_trans G (by grind only)
  have posB t i : 0≤1/b t i := le_of_lt (inverse_positive_of_positive _ (bp t i))
  have rwB t i : s t*(1/b t i)=s t/b t i := by grind only
  have sm i j (_ : dead i=true) (_ : dead j=true) :
      RealConverges (fun t=>realAbs (E t i j)) 0 := by
    have L := limit_mul _ _ _ _ (bl i) (bl j)
    rw [AwgnFieldToolkit.zero_mul] at L
    have L' := dual_scale_const_limit _ C L
    apply scaled_bound_limit_zero _ _ L' (fun t=>(realAbs_bounds _).1)
    intro t
    have G := coarse t i j
    have H:=rwB t i;have J:=rwB t j
    exact le_trans G (by grind only)
  have off i j (I : dead i=true) (J : dead j=false) :
      RealConverges (fun t=>realAbs (E t i j*x t j)) 0 := by
    have BJ : B j=none := by
      cases O:B j
      · rfl
      · simp only [dead,O,Option.isSome_some,Bool.true_eq_false] at J
    cases O:B i with
    | none => simp only [dead,O,Option.isSome_none,Bool.false_eq_true] at I
    | some p =>
      cases Oa:A j with
      | none =>
        have F := limit_mul _ _ _ _ (bl i) sL
        rw [AwgnFieldToolkit.zero_mul] at F
        have G := limit_mul _ _ _ _ F eL
        rw [AwgnFieldToolkit.zero_mul] at G
        apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ (C*C) G) (fun t=>(realAbs_bounds _).1)
        intro t
        have H := abs_product_of_caps _ _ _ _ (coarse t i j) (freex t j BJ Oa)
        have Y := freeN t j BJ Oa
        have B := mul_le_mul_of_nonneg_right Y (mul_nonneg (mul_nonneg C0
          (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))) (mul_nonneg (posB t i) (e0 t)))
        have R := rwB t i
        dsimp only [E]
        calc
          _ ≤ (C*(s t*s t)*(1/b t i)*(1/b t j))*eps t := H
          _ = (1/b t j)*((C*(s t*s t))*((1/b t i)*eps t)) := by grind only
          _ ≤ C*((C*(s t*s t))*((1/b t i)*eps t)) := B
          _ = _ := by grind only
      | some q =>
        have F := limit_mul _ _ _ _ eL (gap p)
        rw [AwgnFieldToolkit.zero_mul] at F
        apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ C F) (fun t=>(realAbs_bounds _).1)
        intro t
        have X := abs_product_of_caps _ _ _ _ (cross t i j p q O BJ Oa) (ownx t j q BJ Oa)
        have S := div_mul_cancel (a:=θ t q) (show s t≠0 by have H:=sp t;grind only)
        have H := mul_le_mul_of_nonneg_left (one t q p) (mul_nonneg (mul_nonneg C0 (e0 t)) (le_of_lt (sp t)))
        dsimp only [E]
        calc
          _ ≤ (C*(s t*s t)*(K-dot (Z t q) (Y t p)))*(eps t*(θ t q/s t)) := X
          _ = (C*eps t*s t)*(θ t q*(K-dot (Z t q) (Y t p))) := by grind only
          _ ≤ (C*eps t*s t)*(K-dot (U t) (Y t p)) := H
          _ = _ := by grind only
  exact inactive_unit_projection_coefficients_vanish dead E rhs x rhsL off sm
    (fun t=>projection_as_gram_solve (W t) (hw t) (U t))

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
