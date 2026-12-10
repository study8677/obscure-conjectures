import AWGNSharpMergedExterior
import AWGNTwoOwnerExternalCross
import AWGNDualThreeBlockScales

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (mul_nonneg)

set_option maxHeartbeats 1600000 in
theorem sharp_merged_exterior_tail {n m d v : Nat} {good : Type}
    (X : Nat→Fin m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (Z : Nat→good→Fin d→R) (E : Nat→Fin v→Fin d→R) (o : Fin v→good)
    (owner : Fin n→Fin m) (w : Nat→Fin m→R) (c : Nat→Fin n→R)
    (s a : Nat→R) (S G K : R)
    (s0 : ∀ t,0≤s t) (a0 : ∀ t,0≤a t) (aL : RealConverges a 0) (S0 : 0≤S) (G0 : 0≤G)
    (w0 : ∀ t j,0≤w t j) (mass : ∀ t,finSum (w t)=1)
    (cap : ∀ t j f,dot (X t j) (Z t f)≤K)
    (budget : ∀ t i,s t*realAbs (c t i)≤a t*w t (owner i))
    (row : ∀ t i j,realAbs (dot (W t i) (Z t j))≤(S*s t)*(K-dot (X t (owner i)) (Z t j)))
    (axis : ∀ t i j,realAbs (dot (E t i) (X t j))≤(S*s t)*(K-dot (X t j) (Z t (o i))))
    (gram : ∀ t i j,realAbs (dot (E t i) (W t j))≤(G*(s t*s t))*(K-dot (X t (owner j)) (Z t (o i)))) :
    let U := fun t=>coordinates (X t) (w t)
    let P := fun t j=>U t j-coordinates (W t) (c t) j
    ∃ b e : Nat→R,
      (∀ t,0≤b t) ∧ RealConverges b 0 ∧ (∀ t,0≤e t) ∧ RealConverges e S ∧
      (∀ t f,dot (U t) (Z t f)≤K ∧
        realAbs (dot (U t) (Z t f)-dot (P t) (Z t f))≤b t*(K-dot (U t) (Z t f))) ∧
      ∀ t i,realAbs (dot (E t i) (P t))≤(s t*e t)*(K-dot (U t) (Z t (o i))) := by
  intro U P
  let b := fun t=>(n:R)*S*a t
  let e := fun t=>S+(n:R)*G*a t
  have n0 : 0≤(n:R) := nat_real_nonnegative _
  have eL : RealConverges e S := by
    have h := limit_add _ _ _ _ (limit_const S) (dual_scale_const_limit _ ((n:R)*G) aL)
    simpa only [AwgnFieldToolkit.add_zero] using h
  refine ⟨b,e,fun t=>mul_nonneg (mul_nonneg n0 S0) (a0 t),
    dual_scale_const_limit _ ((n:R)*S) aL,fun t=>?_,eL,fun t f=>?_,fun t i=>?_⟩
  · have H := mul_nonneg (mul_nonneg n0 G0) (a0 t)
    dsimp [e]
    grind only
  · exact sharp_merged_exterior_score (X t) (W t) (Z t f) owner (w t) (c t)
      (s t) (a t) S K (s0 t) (a0 t) S0 (w0 t) (mass t) (fun j=>cap t j f) (budget t) (fun i=>row t i f)
  · exact sharp_merged_exterior_axis (X t) (W t) (Z t (o i)) (E t i) owner (w t) (c t)
      (s t) (a t) S G K (s0 t) (a0 t) G0 (w0 t) (mass t) (fun j=>cap t j (o i))
      (budget t) (axis t i) (gram t i)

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
