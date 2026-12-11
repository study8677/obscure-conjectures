import AWGNVirtualOwnerScaledDeficits
import AWGNFiniteWeightedRelativeScores
import AWGNOppositePairRayRetune

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_nonneg le_trans)

set_option maxHeartbeats 1700000 in
/-- A relative error charged to the sum of nonnegative raw deficits can
recover each normalized deficit, not merely their aggregate. -/
theorem coupled_normalized_deficit_recovery {n : Nat}
    (X Y : Nat→Fin n→R) (v : Fin n→R) (e a : Nat→R)
    (X0 : ∀ t i,0≤X t i) (e0 : ∀ t,0≤e t) (a0 : ∀ t,0≤a t)
    (eL : RealConverges e 0) (aL : RealConverges a 0)
    (Yl : ∀ i,RealConverges (fun t=>Y t i) (v i))
    (err : ∀ t i,realAbs (X t i-Y t i)≤e t*finSum (X t)+a t) :
    (∀ i,RealConverges (fun t=>X t i) (v i)) ∧
    RealConverges (fun t=>finSum (X t)) (finSum v) := by
  let SX := fun t=>finSum (X t)
  let SY := fun t=>finSum (Y t)
  let er := fun t=>(n:R)*e t
  let ab := fun t=>(n:R)*a t
  have eL' := dual_scale_const_limit _ (n:R) eL
  have aL' := dual_scale_const_limit _ (n:R) aL
  have er0 t : 0≤er t := mul_nonneg (nat_real_nonnegative n) (e0 t)
  have ab0 t : 0≤ab t := mul_nonneg (nat_real_nonnegative n) (a0 t)
  have sum0 t : 0≤SX t := AwgnFieldProjection.finSum_nonneg _ (X0 t)
  have sY : RealConverges SY (finSum v) := limit_finSum Y v Yl
  have sext t : realAbs (SX t-SY t)≤er t*SX t+ab t := by
    have H := abs_sum_of_caps _ _ (err t)
    rw [AwgnFieldProjection.finSum_sub,finSum_const_real] at H
    dsimp only [SX,SY,er,ab]
    exact le_trans H (by grind only)
  have negS : RelativeScoreTail (fun t=> -(SX t)) (fun t=> -(SY t)) 0 := by
    refine ⟨fun t=>by have H:=sum0 t;grind only,er,ab,er0,ab0,eL',aL',?_⟩
    intro t
    have E : -(SX t)- -(SY t)=SY t-SX t := by grind only
    rw [E]
    have D := sext t
    have Eq : realAbs (SY t-SX t)=realAbs (SX t-SY t) := by
      have H := show SY t-SX t= -(SX t-SY t) by grind only
      rw [H]
      unfold realAbs;split <;> split <;> grind only
    rw [Eq]
    grind only
  have sX' := relative_score_tail_limit negS (limit_neg _ _ sY)
  have sX : RealConverges SX (finSum v) := by
    have L:=limit_neg _ _ sX'
    have E : (fun t=> - -(SX t))=SX := by funext t;grind only
    rwa [E,show - -(finSum v)=finSum v by grind only] at L
  refine ⟨?_,sX⟩
  intro i
  have L := limit_add _ _ _ _ (limit_mul _ _ _ _ eL sX) aL
  rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at L
  have D := scaled_bound_limit_zero _ _ L (fun t=>(realAbs_bounds _).1) (fun t=>err t i)
  have S := limit_add _ _ _ _ (limit_from_real_abs_zero _ D) (Yl i)
  have E : (fun t=>X t i-Y t i+Y t i)=(fun t=>X t i) := by funext t;grind only
  rwa [E,AwgnFieldToolkit.zero_add] at S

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
