import AWGNLastRegularCompactRoute
import AWGNMultistageRegularVirtualFrame
import AWGNVirtualOwnerRestriction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

def appendReservedOwner {a : Nat} {Y : Type} (A : Fin a→Y) (B : Y) : Fin (a+1)→Y :=
  Fin.addCases A (fun _ : Fin 1=>B)

theorem append_reserved_owner_left {a : Nat} {Y : Type} (A : Fin a→Y) (B : Y) (i : Fin a) :
    appendReservedOwner A B (Fin.castAdd 1 i)=A i := by
  simp only [appendReservedOwner,Fin.addCases_left]

theorem append_reserved_owner_right {a : Nat} {Y : Type} (A : Fin a→Y) (B : Y) (i : Fin 1) :
    appendReservedOwner A B (Fin.natAdd a i)=B := by
  simp only [appendReservedOwner,Fin.addCases_right]

set_option maxHeartbeats 4800000 in
theorem regular_single_reserve_coefficients {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (B : CentroidBlock m)
    (inj : Function.Injective (appendReservedOwner A B))
    (s eps : Nat→R) (η : Nat→Fin a→R) (θB : Nat→R) :
    let all := appendReservedOwner A B
    let full := fun t=>appendReservedOwner (η t) (0:R)
    let ref := fun t=>appendReservedOwner (η t) (θB t)
    let U := fun t=>coordinates (fun i=>Z t (all i)) (full t)
    let V := fun t=>coordinates (fun i=>Z t (A i)) (η t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (V t)
    let oa := fun i=>virtualOwnerTag A (o i)
    let ob := fun i=>virtualOwnerTag (fun _ : Fin 1=>B) (o i)
    (∀ t i,realAbs (projectionCoefficients (W t) (hw t) (U t) i)≤
      eps t*mixedOwnerRadius (fun i=>virtualOwnerTag all (o i)) s ref t i) →
    (∀ t,U t=V t) ∧
      (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(η t j/s t)) ∧
      (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) := by
  intro all full ref U V x oa ob coeff
  let inc := fun i : Fin a=>Fin.castAdd 1 i
  let last := fun i : Fin 1=>Fin.natAdd a i
  have ii : Function.Injective inc := by
    intro i j h
    have E := congrArg Fin.val h
    change i.val=j.val at E
    exact Fin.ext E
  have part i : (∃ j,i=inc j) ∨ ∃ j,i=last j := by
    refine Fin.addCases (motive:=fun i=>(∃ j,i=inc j) ∨ ∃ j,i=last j) ?_ ?_ i
    · intro i;exact Or.inl ⟨i,rfl⟩
    · intro i;exact Or.inr ⟨i,rfl⟩
  have dis i j : inc i≠last j := by
    intro h
    have E := congrArg Fin.val h
    change i.val=a+j.val at E
    have I:=i.isLt
    omega
  have mask t i (h : ∀ j,inc j≠i) : full t i=0 := by
    rcases part i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact False.elim (h j rfl)
    · exact append_reserved_owner_right _ _ _
  have refE t i : ref t (inc i)=full t (inc i) := by
    change appendReservedOwner (η t) (θB t) (Fin.castAdd 1 i)=appendReservedOwner (η t) (0:R) (Fin.castAdd 1 i)
    rw [append_reserved_owner_left,append_reserved_owner_left]
  have h := virtual_coefficients_restrict_active_labels W hw Z o all inj inc last ii part dis s eps full ref mask refE coeff
  have Amap : (fun i=>all (inc i))=A := funext (append_reserved_owner_left A B)
  have Bmap : (fun i=>all (last i))=(fun _=>B) := funext (append_reserved_owner_right A B)
  have mass t : (fun i=>full t (inc i))=η t := funext (append_reserved_owner_left (η t) (0:R))
  simp only [Amap,Bmap,mass] at h
  have E t : (fun j=>Z t (all (inc j)))=(fun j=>Z t (A j)) := funext (fun j=>congrArg (Z t) (congrFun Amap j))
  refine ⟨?_,?_,?_⟩
  · intro t
    have L := (h.1 t).symm
    rw [E] at L
    exact L
  · intro t i j ib ja
    have H := h.2.1 t i j ib ja
    have J : full t (inc j)=η t j := congrFun (mass t) j
    rw [E,J] at H
    exact H
  · intro t i ib ia
    have H := h.2.2 t i ib ia
    rw [E] at H
    exact H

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
