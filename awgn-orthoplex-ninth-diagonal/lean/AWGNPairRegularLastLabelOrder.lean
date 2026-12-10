import AWGNRegularPartialReserveClosed
import AWGNSecondRegularProperCensus

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem append_reserved_owner_injective {a : Nat} {Y : Type} (A : Fin a→Y) (B : Y)
    (Ai : Function.Injective A) (ne : ∀ i,A i≠B) :
    Function.Injective (appendReservedOwner A B) := by
  intro i j
  refine Fin.addCases (motive:=fun i=>appendReservedOwner A B i=appendReservedOwner A B j→i=j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>appendReservedOwner A B (Fin.castAdd 1 i)=appendReservedOwner A B j→Fin.castAdd 1 i=j) ?_ ?_ j
    · intro j h
      rw [append_reserved_owner_left,append_reserved_owner_left] at h
      exact congrArg (Fin.castAdd 1) (Ai h)
    · intro j h
      rw [append_reserved_owner_left,append_reserved_owner_right] at h
      exact False.elim (ne i h)
  · intro i
    refine Fin.addCases (motive:=fun j=>appendReservedOwner A B (Fin.natAdd a i)=appendReservedOwner A B j→Fin.natAdd a i=j) ?_ ?_ j
    · intro j h
      rw [append_reserved_owner_right,append_reserved_owner_left] at h
      exact False.elim (ne j h.symm)
    · intro j h
      exact congrArg (Fin.natAdd a) (Subsingleton.elim i j)

theorem pair_regular_reserve_label_order {r b : Nat} (S : Fin r→Fin 3) (T : Fin b→Fin 3)
    (Si : Function.Injective S) (Ti : Function.Injective T)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) (dis : ∀ i j,S i≠T j)
    (i j : Fin b) (ne : i≠j) (ij : ∀ l,l=i ∨ l=j) :
    let idx := appendReservedOwner (appendReservedOwner (pairSupportIn S) (pairRegularB (T i))) (pairRegularB (T j))
    Function.Injective idx ∧ (∀ l,∃ z,idx z=l) := by
  intro idx
  have no : ∀ l,(appendReservedOwner (pairSupportIn S) (pairRegularB (T i))) l≠pairRegularB (T j) := by
    refine Fin.addCases (motive:=fun l=>appendReservedOwner (pairSupportIn S) (pairRegularB (T i)) l≠pairRegularB (T j)) ?_ ?_
    · intro l h
      rw [append_reserved_owner_left] at h
      exact pair_support_in_disjoint S T dis l j h
    · intro l h
      rw [append_reserved_owner_right] at h
      have E := congrArg Fin.val h
      change 2+(T i).val=2+(T j).val at E
      exact ne (Ti (Fin.ext (by omega)))
  have J := append_reserved_owner_injective _ _ (append_reserved_owner_injective _ _
    (pair_support_in_injective S Si) (fun l=>pair_support_in_disjoint S T dis l i)) no
  refine ⟨J,fun l=>?_⟩
  rcases pair_support_in_partition S T part l with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact ⟨Fin.castAdd 1 (Fin.castAdd 1 w),by simp only [idx,append_reserved_owner_left]⟩
  · rcases ij w with rfl|rfl
    · exact ⟨Fin.castAdd 1 (Fin.natAdd (2+r) (0:Fin 1)),by
        simp only [idx,append_reserved_owner_left,append_reserved_owner_right]⟩
    · exact ⟨Fin.natAdd ((2+r)+1) (0:Fin 1),by simp only [idx,append_reserved_owner_right]⟩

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
