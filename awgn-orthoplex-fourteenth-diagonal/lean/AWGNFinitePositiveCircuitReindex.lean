import AWGNMinimalNonacutePositiveCircuit
import AWGNProjectionReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent)

theorem fin_surjective_length_le {m n : Nat} (p : Fin m→Fin n) (surj : ∀ i,∃ j,p j=i) : n≤m := by
  let q := fun i=>Classical.choose (surj i)
  have P i : p (q i)=i := Classical.choose_spec (surj i)
  exact fin_injective_length_le q (fun i j e=>(P i).symm.trans ((congrArg p e).trans (P j)))

theorem fin_self_injection_surjective {m : Nat} (p : Fin m→Fin m) (pi : Function.Injective p) :
    ∀ i,∃ j,p j=i := by
  intro i
  apply Classical.byContradiction
  intro no
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h k := (omitFamilyIndex_covers i (p k)).resolve_left (fun e=>no ⟨k,e⟩)
    let q := fun k=>Classical.choose (h k)
    have e k : p k=omitFamilyIndex i (q k) := Classical.choose_spec (h k)
    have qi : Function.Injective q := fun j k eq=>pi ((e j).trans ((congrArg (omitFamilyIndex i) eq).trans (e k).symm))
    have b := fin_injective_length_le q qi
    omega

set_option maxHeartbeats 8500000 in
theorem positive_circuit_reindex {a d : Nat} (V : Fin (a+1)→Fin d→R)
    (w : Fin (a+1)→R) (wp : ∀ j,0<w j) (wz : coordinates V w=(fun _=>0))
    (base : ∀ i,CoordinateIndependent (fun j=>V (omitFamilyIndex i j)))
    (p : Fin (a+1)→Fin (a+1)) (pi : Function.Injective p) :
    ∃ c : Fin (a+1)→R,(∀ j,0<c j) ∧ coordinates (fun j=>V (p j)) c=(fun _=>0) ∧
      CoordinateIndependent (fun j : Fin a=>V (p j.succ)) := by
  have S := fin_self_injection_surjective p pi
  let q := fun i=>Classical.choose (S i)
  have pq i : p (q i)=i := Classical.choose_spec (S i)
  have qp i : q (p i)=i := pi (pq (p i))
  let c := fun i=>w (p i)
  refine ⟨c,fun i=>wp (p i),?_,?_⟩
  · rw [coordinates_reindex V p q qp pq]
    have J : (fun i=>c (q i))=w := funext (fun i=>congrArg w (pq i))
    rw [J]
    exact wz
  have avoid (i : Fin a) : p i.succ≠p 0 := fun e=>Fin.succ_ne_zero i (pi e)
  have map i := (omitFamilyIndex_covers (p 0) (p i.succ)).resolve_left (avoid i)
  let j := fun i=>Classical.choose (map i)
  have je i : p i.succ=omitFamilyIndex (p 0) (j i) := Classical.choose_spec (map i)
  have ji : Function.Injective j := fun u v eq=>Fin.ext (by
    have h := pi ((je u).trans ((congrArg (omitFamilyIndex (p 0)) eq).trans (je v).symm))
    have k := congrArg (fun j : Fin (a+1)=>j.val) h
    change u.val+1=v.val+1 at k
    omega)
  have js := fin_self_injection_surjective j ji
  let jt := fun i=>Classical.choose (js i)
  have jj i : j (jt i)=i := Classical.choose_spec (js i)
  have tt i : jt (j i)=i := ji (jj (j i))
  have Re : (fun i : Fin a=>V (p i.succ))=(fun i=>V (omitFamilyIndex (p 0) (j i))) :=
    funext (fun i=>congrArg V (je i))
  rw [Re]
  exact coordinate_independent_reindex _ j jt tt jj (base (p 0))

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
