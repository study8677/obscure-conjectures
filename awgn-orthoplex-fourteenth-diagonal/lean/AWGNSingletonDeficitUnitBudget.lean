import AWGNCompactRelativeDeficitGeneral
import AWGNRelativeScoreFinitePrefix
import AWGNScaledOwnerEntryBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem bounded_projected_source_singleton_scaled_deficit {d : Nat}
    (M F P Y : Nat→Fin d→R) (s z : Nat→R) (K : R) (p y : Fin d→R)
    (s0 : ∀ t,0≤s t) (zp : ∀ t,0<z t)
    (sL : RealConverges s 0) (rL : RealConverges (fun t=>s t/z t) 0)
    (PL : ∀ j,RealConverges (fun t=>P t j) (p j))
    (YL : ∀ j,RealConverges (fun t=>z t*Y t j) (y j))
    (H : RelativeScoreTail (fun t=>dot (M t) (F t)) (fun t=>dot (P t) (Y t)) K) :
    RealConverges (fun t=>s t*(K-dot (M t) (F t))) 0 := by
  have L j : RealConverges (fun t=>s t*Y t j) 0 := by
    have X := limit_mul _ _ _ _ rL (YL j)
    have E : (fun t=>s t/z t*(z t*Y t j))=(fun t=>s t*Y t j) := by
      funext t
      have A := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t≠0 by have D:=zp t;grind only)
      grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at X
  simpa only [Lean.Grind.Semiring.one_mul,AwgnFieldProjection.dot_zero_right,show -(0:R)=0 by grind only] using
    compact_relative_deficit_general M F P Y (fun _=>1) s K p (fun _=>0)
      (fun _=>by grind only) s0 (by simpa only [Lean.Grind.Semiring.one_mul] using sL)
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using PL j) L H

theorem actual_convex_deficit_budget {a d : Nat}
    (Z : Fin a→Fin d→R) (F : Fin d→R) (θ : Fin a→R)
    (K : R) (θ0 : ∀ i,0≤θ i) (mass : finSum θ=1)
    (cap : ∀ i,dot (Z i) F≤K) :
    let U := coordinates Z θ
    (K-dot U F=finSum (fun i=>θ i*(K-dot (Z i) F))) ∧
      ∀ i,θ i*(K-dot (Z i) F)≤K-dot U F := by
  intro U
  have gap : K-dot U F=finSum (fun i=>θ i*(K-dot (Z i) F)) := by
    rw [AwgnFieldProjection.dot_comm U F]
    unfold U
    rw [AwgnFieldProjection.dot_coordinates]
    have E : (fun i=>θ i*(K-dot (Z i) F))=(fun i=>K*θ i-θ i*dot F (Z i)) := by
      funext i;rw [AwgnFieldProjection.dot_comm];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,mass]
    grind only
  refine ⟨gap,fun i=>?_⟩
  rw [gap]
  exact nonnegative_finSum_term_le (fun j=>θ j*(K-dot (Z j) F))
    (fun j=>mul_nonneg (θ0 j) (by have H:=cap j;grind only)) i

set_option maxHeartbeats 1800000 in
theorem singleton_unit_axis_forcing_and_gram {a d : Nat}
    (Z : Nat→Fin a→Fin d→R) (D W : Nat→Fin d→R) (θ : Nat→Fin a→R)
    (s : Nat→R) (K C G : R)
    (sp : ∀ t,0<s t) (θ0 : ∀ t i,0≤θ t i) (mass : ∀ t,finSum (θ t)=1)
    (G0 : 0≤G) (cap : ∀ t i,dot (Z t i) (D t)≤K)
    (force : ∀ t i,realAbs (dot (W t) (Z t i))≤C*s t*(K-dot (Z t i) (D t)))
    (E : Nat→Fin a→R)
    (gram : ∀ t i,realAbs (E t i)≤G*(s t*s t)*(K-dot (Z t i) (D t)))
    (L : RealConverges (fun t=>s t*(K-dot (coordinates (Z t) (θ t)) (D t))) 0) :
    RealConverges (fun t=>realAbs (dot (coordinates (Z t) (θ t)) (W t))) 0 ∧
    ∀ i,RealConverges (fun t=>realAbs (E t i)*(θ t i/s t)) 0 := by
  have forceL := dual_scale_const_limit _ C L
  have gramL := dual_scale_const_limit _ G L
  have budget t := actual_convex_deficit_budget (Z t) (D t) (θ t) K (θ0 t) (mass t) (cap t)
  constructor
  · apply scaled_bound_limit_zero _ _ forceL (fun t=>(realAbs_bounds _).1)
    intro t
    rw [dot_comm,dot_coordinates]
    have H := abs_sum_of_caps (fun i=>θ t i*dot (W t) (Z t i))
      (fun i=>(C*s t)*(θ t i*(K-dot (Z t i) (D t)))) (fun j=>by
        rw [site_abs_mul_nonnegative _ _ (θ0 t j)]
        have P := mul_le_mul_of_nonneg_left (force t j) (θ0 t j)
        exact le_trans P (by grind only))
    rw [AwgnFieldProjection.finSum_scale,←(budget t).1] at H
    exact le_trans H (by grind only)
  · intro i
    apply scaled_bound_limit_zero _ _ gramL
    · intro t
      have P := mul_nonneg (θ0 t i) (le_of_lt (inverse_positive_of_positive _ (sp t)))
      have H := mul_nonneg (realAbs_bounds (E t i)).1 P
      grind only
    · intro t
      let gap := K-dot (Z t i) (D t)
      have P := mul_nonneg (θ0 t i) (le_of_lt (inverse_positive_of_positive _ (sp t)))
      have nonneg : 0≤θ t i/s t := by grind only
      have Q := mul_le_mul_of_nonneg_right (gram t i) nonneg
      have X := mul_le_mul_of_nonneg_left ((budget t).2 i) (mul_nonneg G0 (le_of_lt (sp t)))
      have Y := AwgnFieldToolkit.div_mul_cancel (a:=θ t i) (show s t≠0 by have D:=sp t;grind only)
      calc
        _ ≤ (G*(s t*s t)*gap)*(θ t i/s t) := Q
        _ = (G*s t*gap)*((θ t i/s t)*s t) := by grind only
        _ = (G*s t)*(θ t i*gap) := by rw [Y];grind only
        _ ≤ _ := le_trans X (by grind only)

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
