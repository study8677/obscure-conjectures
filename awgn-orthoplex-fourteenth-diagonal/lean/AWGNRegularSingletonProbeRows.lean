import AWGNPairRegularPriorActiveGauge
import AWGNManyAtomRetunedRooms

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos)

theorem singleton_probe_row_coordinates {a d : Nat}
    (X : Fin a→Fin d→R) (i : Fin a) (z : R) :
    coordinates X (fun l=>if l=i then z else 0)=(fun j=>z*X i j) := by
  funext j
  unfold coordinates
  have E : (fun l=>(if l=i then z else 0)*X l j)=(fun l=>if l=i then z*X i j else 0) := by
    funext l
    by_cases P : l=i
    · subst l;simp only [ite_true]
    · simp only [P,ite_false,AwgnFieldToolkit.zero_mul]
  rw [E,AwgnFieldProjection.finSum_single]

set_option maxHeartbeats 3100000 in
theorem singleton_probe_row_has_prior_room {a d : Nat}
    (X : Nat→Fin a→Fin d→R) (i : Fin a) (z g : Nat→R) (η : Nat→Fin a→R)
    (v : Fin d→R) (C : R) (Cp : 0<C)
    (zp : ∀ t,0<z t) (gp : ∀ t,0<g t) (ep : ∀ t j,0<η t j)
    (cal : RealConverges (fun t=>g t*η t i/z t) C)
    (vL : ∀ j,RealConverges (fun t=>z t*X t i j) (v j)) :
    let D := fun t l=>if l=i then z t else (0:R)
    (∀ j,RealConverges (fun t=>coordinates (X t) (D t) j) (v j)) ∧
    ∀ l,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t l/(g t*η t l))≤B := by
  intro D
  refine ⟨fun j=>?_,fun l=>?_⟩
  · have E t : coordinates (X t) (D t) j=z t*X t i j :=
      congrFun (singleton_probe_row_coordinates (X t) i (z t)) j
    simpa only [E] using vL j
  · by_cases li : l=i
    · subst l
      have L := convergent_inverse_of_positive_limit _ _ Cp cal
      obtain ⟨B,Bp,bd⟩ := dual_global_positive_bound_of_convergence _ _ L
      refine ⟨B,le_of_lt Bp,0,fun t _=>?_⟩
      have eq : D t i/(g t*η t i)=1/(g t*η t i/z t) := by
        have J := mul_pos (gp t) (ep t i)
        have P := (dual_positive_quantities_nonzero _ _ J (zp t)).2.2.2
        have E := AwgnFieldToolkit.div_mul_cancel (a:=g t*η t i) (show z t≠0 by have Z:=zp t;grind only)
        have I := AwgnFieldToolkit.div_mul_cancel (a:=1) (show g t*η t i/z t≠0 by grind only)
        have H := AwgnFieldToolkit.div_mul_cancel (a:=z t) (show g t*η t i≠0 by grind only)
        have A := AwgnFieldToolkit.div_mul_cancel (a:=1) (show g t*η t i≠0 by grind only)
        simp only [D,ite_true]
        have B : (z t/(g t*η t i))*(g t*η t i)=(1/(g t*η t i/z t))*(g t*η t i) := by grind only
        have Q := congrArg (fun x:R=>x*(1/(g t*η t i))) B
        grind only
      rw [eq]
      exact bd t
    · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
      have E : D t l/(g t*η t l)=0 := by simp only [D,li,ite_false];grind only
      rw [E]
      unfold realAbs
      split <;> grind only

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
