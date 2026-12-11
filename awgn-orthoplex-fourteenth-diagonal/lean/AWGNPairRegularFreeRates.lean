import AWGNPairRegularMixedGauges
import AWGNNestedRoomFiniteMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 3600000 in
theorem pair_regular_merged_free_scale {b : Nat}
    (s w : Nat→R) (z β : Nat→Fin b→R) (c : Fin b→R)
    (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (βp : ∀ t i,0<β t i) (cp : ∀ i,0<c i)
    (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rw : RealConverges (fun t=>s t/w t) 0) (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (rs : ∀ i,RealConverges (fun t=>w t*β t i/z t i) (c i)) :
    let M := fun t=>1+finSum (β t)
    RealConverges (fun t=>s t*M t) 0 ∧
    ∀ i,RealConverges (fun t=>s t*M t/β t i) 0 := by
  intro M
  have wβ i : RealConverges (fun t=>w t*β t i) 0 := by
    have L := limit_mul _ _ _ _ (rs i) (zL i)
    simp only [AwgnFieldToolkit.mul_zero] at L
    have E t : (w t*β t i/z t i)*z t i=w t*β t i :=
      div_mul_cancel (show z t i≠0 by have P:=zp t i;grind only)
    simpa only [E] using L
  have sum := limit_finSum (fun t i=>w t*β t i) (fun _=>0) wβ
  rw [AwgnFieldProjection.finSum_zero] at sum
  have W := limit_add _ _ _ _ wL sum
  simp only [AwgnFieldToolkit.add_zero] at W
  have Eq t : w t+finSum (fun i=>w t*β t i)=w t*M t := by
    rw [AwgnFieldProjection.finSum_scale]
    dsimp [M];grind only
  have wm : RealConverges (fun t=>w t*M t) 0 := by simpa only [Eq] using W
  refine ⟨?_,?_⟩
  · have L := limit_mul _ _ _ _ rw wm
    simp only [AwgnFieldToolkit.zero_mul] at L
    have E t : (s t/w t)*(w t*M t)=s t*M t := by
      have H := div_mul_cancel (a:=s t) (show w t≠0 by have P:=wp t;grind only)
      grind only
    simpa only [E] using L
  · intro i
    have inv := convergent_inverse_of_positive_limit (fun t=>w t*β t i/z t i) (c i) (cp i) (rs i)
    have L := limit_mul _ _ _ _ (limit_mul _ _ _ _ (rz i) wm) inv
    simp only [AwgnFieldToolkit.zero_mul] at L
    have E t : ((s t/z t i)*(w t*M t))*(1/(w t*β t i/z t i))=s t*M t/β t i := by
      have zs : z t i≠0 := by have P:=zp t i;grind only
      have bs : β t i≠0 := by have P:=βp t i;grind only
      have m1 := div_mul_cancel (a:=s t) zs
      have m2 := div_mul_cancel (a:=w t*β t i) zs
      have m3 := div_mul_cancel (a:=s t*M t) bs
      have m4 := div_mul_cancel (a:=1) bs
      have g := (dual_positive_quantities_nonzero _ _ (mul_pos (wp t) (βp t i)) (zp t i)).2.2.2
      have m5 := div_mul_cancel (a:=1) (show w t*β t i/z t i≠0 by grind only)
      have H := congrArg (fun x:R=>x*(1/β t i)) (show
        (((s t/z t i)*(w t*M t))*(1/(w t*β t i/z t i)))*β t i=(s t*M t/β t i)*β t i by grind only)
      grind only
    simpa only [E] using L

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
