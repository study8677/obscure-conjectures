import AWGNEighthPairSingletonActiveMask
import AWGNPhysicalLabelledVirtualProxy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

theorem virtual_owner_tag_exact {a m : Nat} (L : Fin a→CentroidBlock m) (inj : Function.Injective L)
    (D : CentroidBlock m) (i : Fin a) (H : D=L i) :
    virtualOwnerTag L D=some i := by
  classical
  let E : ∃ j,D=L j := ⟨i,H⟩
  unfold virtualOwnerTag
  rw [dite_eq_left E]
  congr 1
  exact inj ((Classical.choose_spec E).symm.trans H)

theorem virtual_owner_tag_eq_none {a m : Nat} (L : Fin a→CentroidBlock m)
    (D : CentroidBlock m) (H : ∀ i,D≠L i) :
    virtualOwnerTag L D=none := by
  classical
  unfold virtualOwnerTag
  rw [dite_eq_right (fun ⟨i,h⟩=>H i h)]

noncomputable def pairSingletonActiveOwner {m : Nat} (L : Fin 5→CentroidBlock m) (D : CentroidBlock m) : Option (Fin 5) :=
  match virtualOwnerTag L D with
  | none=>none
  | some i=>if pairSingletonActive i then some i else none

theorem pair_singleton_inactive_label_is_B {m : Nat} (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (i : Fin 5) (H : pairSingletonActive i=false) :
    ∃ j : Fin 2,pairSingletonJoin A (Fin.cases D B) i=B j := by
  revert H
  refine pair_singleton_fin_five_cases (fun i=>pairSingletonActive i=false→∃ j,pairSingletonJoin A (Fin.cases D B) i=B j) (fun j=>?_)
    (fun H=>by cases H) (fun j _=>⟨j,rfl⟩) i
  refine Fin.cases (fun H=>by cases H) (fun k=>?_ ) j
  have E : k.succ=(1:Fin 2) := Fin.ext (by have K:=k.isLt;change k.val+1=1;omega)
  rw [E]
  intro H
  cases H

theorem pair_singleton_B_slot {m : Nat} (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (i : Fin 2) :
    pairSingletonJoin A (Fin.cases D B) i.succ.succ.succ=B i := rfl

theorem pair_singleton_active_owner_info {m : Nat}
    (A B : Fin 2→CentroidBlock m) (D E : CentroidBlock m) :
    let L := pairSingletonJoin A (Fin.cases D B)
    let a := pairSingletonActiveOwner L E
    let b := virtualOwnerTag B E
    (∀ i,a=some i→E=L i ∧ pairSingletonActive i=true ∧ virtualOwnerTag L E=some i) ∧
    (b=none→a=virtualOwnerTag L E) ∧
    (a=none→b=none→∀ j,E≠L j) := by
  intro L a b
  constructor
  · intro i H
    cases G:virtualOwnerTag L E with
    | none => simp only [a,pairSingletonActiveOwner,G,reduceCtorEq] at H
    | some j =>
      cases I:pairSingletonActive j
      · simp only [a,pairSingletonActiveOwner,G,I,Bool.false_eq_true,ite_false,reduceCtorEq] at H
      · simp only [a,pairSingletonActiveOwner,G,I,ite_true,Option.some.injEq] at H
        subst i
        exact ⟨virtual_owner_some_label _ _ _ G,I,rfl⟩
  · have E1 (N : b=none) : a=virtualOwnerTag L E := by
      cases G:virtualOwnerTag L E with
      | none => simp only [a,pairSingletonActiveOwner,G]
      | some j =>
        cases I:pairSingletonActive j
        · have K := virtual_owner_some_label _ _ _ G
          obtain ⟨i,h⟩ := pair_singleton_inactive_label_is_B A B D j I
          exact False.elim ((virtual_owner_none_outside B E N i) (K.trans h))
        · simp only [a,pairSingletonActiveOwner,G,I,ite_true]
    exact ⟨E1,fun na nb=>virtual_owner_none_outside _ _ (by rw [←E1 nb,na])⟩

theorem pair_singleton_masked_physical_weight {d : Nat}
    (A : Fin 2→Fin d→R) (B : Fin 3→Fin d→R) (u : Fin 2→R) (v : Fin 3→R) :
    let X := maskOwnerSource pairSingletonActive (pairSingletonJoin A B)
    let θ := fun i=>if pairSingletonActive i then pairSingletonJoin u v i else 0
    coordinates X θ=(fun j=>coordinates A u j+v 0*B 0 j) ∧ finSum θ=finSum u+v 0 := by
  intro X θ
  refine ⟨?_,pair_singleton_head_mass u v⟩
  have E : coordinates X θ=coordinates X (pairSingletonJoin u v) := by
    funext j;unfold coordinates;congr 1;funext i
    cases H:pairSingletonActive i
    · simp only [X,θ,maskOwnerSource,H,Bool.false_eq_true,ite_false,AwgnFieldToolkit.mul_zero]
    · simp only [θ,H,ite_true]
  exact E.trans (pair_singleton_head_coordinates _ _ _ _)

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
