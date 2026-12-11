import AWGNLastRegularPhysicalMaskedRoute
import AWGNMultistageRegularFullActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

theorem regular_one_mass_sum (x : R) : finSum (fun _ : Fin 1=>x)=x := by
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
  grind only

theorem appended_reserved_owner_mass {a : Nat} (α : Fin a→R) (v : R) :
    finSum (appendReservedOwner α v)=finSum α+v := by
  unfold appendReservedOwner
  rw [joined_atom_sum,regular_one_mass_sum]

theorem regular_join_two_form {a : Nat} {Y : Type} (A : Fin a→Y) (B C : Y) :
    (Fin.addCases (motive:=fun _ : Fin (a+2)=>Y) A (Fin.cases B (fun _ : Fin 1=>C)))=
      appendReservedOwner (appendReservedOwner A B) C := by
  funext i
  refine Fin.addCases (motive:=fun i=>(Fin.addCases (motive:=fun _ : Fin (a+2)=>Y) A
    (Fin.cases B (fun _ : Fin 1=>C))) i=appendReservedOwner (appendReservedOwner A B) C i) ?_ ?_ i
  · intro j
    have E : (Fin.castAdd 2 j : Fin (a+2))=Fin.castAdd 1 (Fin.castAdd 1 j) := Fin.ext rfl
    rw [Fin.addCases_left,E,append_reserved_owner_left,append_reserved_owner_left]
  · intro j
    rw [Fin.addCases_right]
    refine Fin.cases (motive:=fun j=>Fin.cases B (fun _ : Fin 1=>C) j=
      appendReservedOwner (appendReservedOwner A B) C (Fin.natAdd a j)) ?_ ?_ j
    · have E : Fin.natAdd a (0:Fin 2)=Fin.castAdd 1 (Fin.natAdd a (0:Fin 1)) := Fin.ext (by simp)
      rw [Fin.cases_zero,E,append_reserved_owner_left,append_reserved_owner_right]
    · intro i
      have E : Fin.natAdd a i.succ=Fin.natAdd (a+1) i := Fin.ext (by simp only [Fin.val_natAdd,Fin.val_succ];omega)
      rw [Fin.cases_succ,E,append_reserved_owner_right]

theorem regular_join_two_vectors_form {a d : Nat}
    (A : Fin a→Fin d→R) (B C : Fin d→R) :
    joinVectors A (Fin.cases B (fun _ : Fin 1=>C))=appendReservedOwner (appendReservedOwner A B) C :=
  regular_join_two_form A B C

set_option maxHeartbeats 3400000 in
theorem regular_reserve_virtual_calibration (q z : Nat→R)
    (qp : ∀ t,0<q t) (zp : ∀ t,0<z t) :
    (∀ t,0<z t/q t) ∧ RealConverges (fun t=>q t*(z t/q t)/z t) 1 := by
  refine ⟨fun t=>(dual_positive_quantities_nonzero _ _ (zp t) (qp t)).2.2.2,?_⟩
  have E t : q t*(z t/q t)/z t=1 := by
    have A := div_mul_cancel (a:=z t) (show q t≠0 by have P:=qp t;grind only)
    have B := div_mul_cancel (a:=1) (show z t≠0 by have P:=zp t;grind only)
    grind only
  simpa only [E] using limit_const (1:R)

set_option maxHeartbeats 4100000 in
theorem regular_reserve_weighted_profile_after_mask
    (s q z N P : Nat→R) (sp : ∀ t,0<s t) (qp : ∀ t,0<q t)
    (pN : ∀ t,0<N t) (low : ∀ t,(1/2:R)≤N t) (can : ∀ t,z t*P t=1)
    (room : RealConverges (fun t=>s t/q t) 0) :
    RealConverges (fun t=>s t*P t*((z t/q t)/N t)) 0 := by
  have E t : s t*P t*((z t/q t)/N t)=(s t/q t)*(1/N t) := by
    have A := can t
    grind only
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ 2 room)
  · intro t
    rw [E]
    exact mul_nonneg (frame_div_nonnegative _ _ (le_of_lt (sp t)) (qp t))
      (le_of_lt (inverse_positive_of_positive _ (pN t)))
  · intro t
    have B := div_mul_cancel (a:=1) (show N t≠0 by have H:=pN t;grind only)
    have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (low t) (show (0:R)≤2 by grind only)
    have U : 1/N t≤2 := by apply positive_scale_le_cancel (pN t);grind only
    rw [E]
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U (frame_div_nonnegative _ _ (le_of_lt (sp t)) (qp t))
    grind only

theorem regular_nested_base_room {a : Nat} (i : Fin a) (s g q : Nat→R) (α : Nat→Fin a→R)
    (sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (qp : ∀ t,0<q t)
    (ap : ∀ t j,0<α t j) (am : ∀ t,finSum (α t)=1)
    (old : RealConverges (fun t=>s t/(g t*α t i)) 0) (gap : RealConverges (fun t=>g t/q t) 0) :
    RealConverges (fun t=>s t/q t) 0 := by
  apply nested_room_from_pointwise_comparison s (fun t=>q t*α t i) q 1 (fun t=>le_of_lt (sp t))
    (fun t=>mul_pos (qp t) (ap t i)) qp (by grind only) ?_
    (nested_fine_room_product s g q (fun t=>α t i) gp qp (fun t=>ap t i) old gap)
  intro t
  have X := nonnegative_finSum_term_le (α t) (fun j=>le_of_lt (ap t j)) i
  rw [am t] at X
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left X (le_of_lt (qp t))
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
