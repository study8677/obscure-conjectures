import AWGNSecondDifferenceNormalizer
import AWGNStableThreeReferenceBalance

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- One common positive reciprocal normalizes the first pair's
difference against any finite family of perpendicular tests. -/
theorem shared_difference_normalizer {k : Nat}
    (h j w u : Nat→R) (a b : Nat→Fin k→R) (A B : R)
    (ap : 0<A) (bn : B<0) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (hL : RealConverges (fun t=>w t*h t) A) (jL : RealConverges (fun t=>u t*j t) B)
    (aL : ∀ i,RealConverges (fun t=>w t*a t i) 0) (bL : ∀ i,RealConverges (fun t=>u t*b t i) 0) :
    ∃ d : Nat→R,(∀ t,0<d t) ∧ RealConverges (fun t=>d t*(h t-j t)) 1 ∧
      ∀ i,RealConverges (fun t=>d t*(a t i-b t i)) 0 := by
  have z0 (x : Nat→R) : RealConverges (fun t=>x t*0) 0 := by
    simp only [AwgnFieldToolkit.mul_zero]
    exact limit_const 0
  obtain ⟨d,dp,dL,_⟩ := second_difference_has_normalizer h j (fun _=>0) (fun _=>0) w u A B ap bn wp up hL jL (z0 w) (z0 u)
  refine ⟨d,dp,dL,fun i=>?_⟩
  obtain ⟨e,ep,eL,eD⟩ := second_difference_has_normalizer h j (fun t=>a t i) (fun t=>b t i) w u A B
    ap bn wp up hL jL (aL i) (bL i)
  have el : RealConverges (fun t=>d t/e t) 1 := by
    have C : (1:R)/1=1 := by grind only
    rw [←C]
    apply stable_ratio_from_scaled_limits d e (fun t=>h t-j t) 1 1 (by grind only)
    · have E : (fun t=>(h t-j t)*d t)=(fun t=>d t*(h t-j t)) := by funext t;grind only
      rwa [E]
    · have E : (fun t=>(h t-j t)*e t)=(fun t=>e t*(h t-j t)) := by funext t;grind only
      rwa [E]
    · exact ⟨0,fun t _=>by have P:=ep t;grind only⟩
  have L := limit_mul _ _ _ _ el eD
  rw [AwgnFieldToolkit.mul_zero] at L
  have E : (fun t=>d t/e t*(e t*(a t i-b t i)))=(fun t=>d t*(a t i-b t i)) := by
    funext t
    have K : (d t/e t)*e t=d t := AwgnFieldToolkit.div_mul_cancel (by have P:=ep t;grind only)
    grind only
  rwa [E] at L

/-- Read the three-coordinate difference column, with first
coordinate normalized to one and the two perpendicular limits zero. -/
theorem three_reference_normalized_difference
    (A : Nat→Fin 2→Fin 3→R) (u : Nat→Fin 2→R) (a b : R)
    (ap : 0<a) (bn : b<0) (up : ∀ t i,0<u t i)
    (pos : RealConverges (fun t=>u t 0*A t 0 0) a)
    (neg : RealConverges (fun t=>u t 1*A t 1 0) b)
    (off : ∀ i j : Fin 2,RealConverges (fun t=>u t i*A t i j.succ) 0) :
    ∃ d : Nat→R,(∀ t,0<d t) ∧
      (∀ j,RealConverges (fun t=>d t*(A t 0 j-A t 1 j))
        (AwgnFieldProjection.basisVec 0 j)) ∧
      RealConverges (fun t=>d t*(A t 0 0-A t 1 0)) 1 := by
  obtain ⟨d,dp,dL,other⟩ := shared_difference_normalizer (fun t=>A t 0 0) (fun t=>A t 1 0)
    (fun t=>u t 0) (fun t=>u t 1) (fun t j=>A t 0 j.succ) (fun t j=>A t 1 j.succ)
    a b ap bn (fun t=>up t 0) (fun t=>up t 1) pos neg (off 0) (off 1)
  refine ⟨d,dp,fun j=>?_,dL⟩
  refine Fin.cases ?_ (fun i=>?_) j
  · simpa only [AwgnFieldProjection.basisVec,ite_true] using dL
  · simpa only [AwgnFieldProjection.basisVec,Fin.succ_ne_zero,ite_false] using other i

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
