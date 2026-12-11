import AWGNSecondBalancePrimaryWeightRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem second_difference_has_normalizer
    (h k g j w u : Nat→R) (A B : R) (ap : 0<A) (bn : B<0)
    (wP : ∀ t,0<w t) (uP : ∀ t,0<u t)
    (hL : RealConverges (fun t=>w t*h t) A) (kL : RealConverges (fun t=>u t*k t) B)
    (gL : RealConverges (fun t=>w t*g t) 0) (jL : RealConverges (fun t=>u t*j t) 0) :
    ∃ d : Nat→R,(∀ t,0<d t) ∧
      RealConverges (fun t=>d t*(h t-k t)) 1 ∧
      RealConverges (fun t=>d t*(g t-j t)) 0 := by
  let D := fun t=>h t-k t
  obtain ⟨N,hn⟩ := limit_strict_positive_eventually hL ap
  have neg := limit_neg _ _ kL
  obtain ⟨M,kn⟩ := limit_strict_positive_eventually neg (show 0< -B by grind only)
  have H t (ht : N+M≤t) : 0<h t ∧ k t<0 := by
    have A := hn t (by omega)
    have B := kn t (by omega)
    constructor
    · by_cases J : 0<h t
      · exact J
      · have E := mul_nonneg (AwgnFieldToolkit.le_of_lt (wP t)) (show 0≤ -(h t) by grind only)
        grind only
    · by_cases J : k t<0
      · exact J
      · have E := mul_nonneg (AwgnFieldToolkit.le_of_lt (uP t)) (show 0≤k t by grind only)
        grind only
  let d := fun t=>if N+M≤t then 1/D t else 1
  have Dp t (ht : N+M≤t) : 0<D t := by have J:=H t ht;dsimp [D];grind only
  have dq t (ht : N+M≤t) : d t*D t=1 := by
    dsimp [d]
    rw [ite_eq_left ht]
    exact AwgnFieldToolkit.div_mul_cancel (by have J:=Dp t ht;grind only)
  refine ⟨d,fun t=>?_,?_,?_⟩
  · dsimp [d]
    split
    · exact inverse_positive_of_positive _ (Dp _ ‹_›)
    · grind only
  · exact limit_congr_eventually_equal _ _ _ (limit_const 1) ⟨N+M,fun t ht=>(dq t ht).symm⟩
  · have g0 : RealConverges (fun t=>g t/h t) 0 := by
      have L := stable_ratio_from_scaled_limits g h w 0 A ap gL hL ⟨N+M,fun t ht=>by have Q:=(H t ht).1;grind only⟩
      rwa [show (0:R)/A=0 by grind only] at L
    have j0 : RealConverges (fun t=>j t/(-k t)) 0 := by
      have Z : RealConverges (fun t=>u t*(-k t)) (-B) := by
        have E : (fun t=> -(u t*k t))=(fun t=>u t*(-k t)) := by funext t;grind only
        rwa [E] at neg
      have L := stable_ratio_from_scaled_limits j (fun t=>-k t) u 0 (-B) (by grind only) jL Z
        ⟨N+M,fun t ht=>by have Q:=(H t ht).2;grind only⟩
      rwa [show (0:R)/(-B)=0 by grind only] at L
    let A := fun t=>if N+M≤t then d t*h t else 0
    let B := fun t=>if N+M≤t then d t*(-k t) else 0
    have dp t (ht : N+M≤t) : 0≤d t := by
      unfold d;rw [ite_eq_left ht]
      exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (Dp t ht))
    have A0 t : 0≤A t := by
      unfold A
      split
      · exact mul_nonneg (dp t ‹_›) (AwgnFieldToolkit.le_of_lt (H t ‹_›).1)
      · exact AwgnFieldToolkit.le_refl
    have B0 t : 0≤B t := by
      unfold B
      split
      · have L := (H t ‹_›).2
        exact mul_nonneg (dp t ‹_›) (by grind only)
      · exact AwgnFieldToolkit.le_refl
    have A1 t : A t≤1 := by
      unfold A
      split
      · have E := dq t ‹_›
        have Z := (H t ‹_›).2
        have T := mul_nonneg (dp t ‹_›) (show 0≤ -k t by grind only)
        dsimp [D] at E
        grind only
      · grind only
    have B1 t : B t≤1 := by
      unfold B
      split
      · have E := dq t ‹_›
        have T := mul_nonneg (dp t ‹_›) (AwgnFieldToolkit.le_of_lt (H t ‹_›).1)
        dsimp [D] at E
        grind only
      · grind only
    have F := limit_sub _ _ _ _ (bounded_weight_times_vanishing A _ A0 A1 g0)
       (bounded_weight_times_vanishing B _ B0 B1 j0)
    have Z : (0:R)-0=0 := by grind only
    rw [Z] at F
    apply limit_congr_eventually_equal _ _ _ F
    refine ⟨N+M,fun t ht=>?_⟩
    have hq : (g t/h t)*h t=g t := AwgnFieldToolkit.div_mul_cancel (by have J:=(H t ht).1;grind only)
    have kq : (j t/(-k t))*(-k t)=j t := AwgnFieldToolkit.div_mul_cancel (by have J:=(H t ht).2;grind only)
    dsimp [A,B]
    rw [ite_eq_left ht,ite_eq_left ht]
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
