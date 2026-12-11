import AWGNNestedPairSingletonPositiveWeights
import AWGNOppositePairRayRetune

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left div_mul_cancel)

set_option maxHeartbeats 4200000 in
theorem vanishing_times_eventually_abs_bounded (a b : Nat→R) (B : R) (_Bp : 0≤B)
    (aL : RealConverges a 0) (bound : ∃ N,∀ t,N≤t→realAbs (b t)≤B) :
    RealConverges (fun t=>a t*b t) 0 := by
  apply limit_from_real_abs_zero
  have L := limit_real_abs_general _ _ aL
  have z : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  rw [z] at L
  have C := dual_scale_const_limit _ B L
  obtain ⟨N,nb⟩ := bound
  intro eps ep
  obtain ⟨T,TL⟩ := C eps ep
  refine ⟨T+N,fun t ht=>?_⟩
  have A := abs_product_of_caps (a t) (b t) (realAbs (a t)) B AwgnFieldToolkit.le_refl (nb t (by omega))
  have X := TL t (by omega)
  have Y := (realAbs_bounds (a t*b t)).1
  grind only

set_option maxHeartbeats 6000000 in
theorem many_atom_correction_positive {a b : Nat}
    (w : Nat→R) (α : Nat→Fin a→R) (D : Nat→Fin b→Fin a→R) (c : Nat→Fin b→R)
    (wp : ∀ t,0<w t) (ap : ∀ t i,0<α t i)
    (cs : ∀ j,RealConverges (fun t=>c t j) 0)
    (δ : ∀ j i,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(w t*α t i))≤B) :
    let off := fun t i=>finSum (fun j=>c t j*D t j i)/w t
    (∀ i,RealConverges (fun t=>off t i/α t i) 0) ∧
    ∃ J : Nat,∀ t i,0<α (t+J) i+off (t+J) i ∧
      α (t+J) i≤2*(α (t+J) i+off (t+J) i) ∧ α (t+J) i+off (t+J) i≤2*α (t+J) i := by
  intro off
  have F i : RealConverges (fun t=>off t i/α t i) 0 := by
    have one j := δ j i
    have part j : RealConverges (fun t=>c t j*(D t j i/(w t*α t i))) 0 := by
      obtain ⟨B,B0,h⟩ := one j
      exact vanishing_times_eventually_abs_bounded (fun t=>c t j) (fun t=>D t j i/(w t*α t i)) B B0 (cs j) h
    have H := limit_finSum _ (fun _=>0) part
    rw [AwgnFieldProjection.finSum_zero] at H
    have E t : finSum (fun j=>c t j*(D t j i/(w t*α t i)))=off t i/α t i := by
      have wp' := wp t
      have ap' := ap t i
      have wp0 : w t≠0 := by grind only
      have ap0 : α t i≠0 := by grind only
      have p := mul_pos wp' ap'
      have p0 : w t*α t i≠0 := by grind only
      have inv := div_mul_cancel (a:=1) p0
      have invW := div_mul_cancel (a:=1) wp0
      have invA := div_mul_cancel (a:=1) ap0
      have I : (1/(w t*α t i))=(1/w t)*(1/α t i) := by
        have E := congrArg (fun x:R=>x*(1/(w t*α t i))) (show
          (1/(w t*α t i))*(w t*α t i)=((1/w t)*(1/α t i))*(w t*α t i) by grind only)
        grind only
      have E' : (fun j=>c t j*(D t j i/(w t*α t i)))=
          (fun j=>(1/(w t*α t i))*(c t j*D t j i)) := by funext j;grind only
      rw [E',AwgnFieldProjection.finSum_scale,I]
      dsimp [off]
      grind only
    simpa only [E] using H
  exact ⟨F,nested_signed_weights_of_small_relative α off ap F⟩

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
