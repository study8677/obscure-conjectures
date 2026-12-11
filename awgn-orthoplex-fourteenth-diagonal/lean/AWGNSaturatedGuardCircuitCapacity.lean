import AWGNFourteenthRankThreeCircuitExteriorGuardCapacity
import AWGNFinitePositiveCircuitReindex
import AWGNCompactHalfplaneTerminalDispatch
import Init.Data.List.Count
import Init.Data.List.Nat.Pairwise

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)

-- Removing two slots bounds the number of occupied guard labels. List order
-- is only used to enumerate the complementary guard labels without repetition.
set_option maxHeartbeats 11000000 in
theorem circuit_two_foreign_slots_exterior_count {a b u : Nat}
    (I : Fin (a+2)→Fin u) (tag : Fin b→Fin u) (ti : Function.Injective tag)
    (i j : Fin (a+2)) (ij : i≠j)
    (ni : ∀ d,I i≠tag d) (nj : ∀ d,I j≠tag d) :
    ∃ (c : Nat) (G : Fin c→Fin b),Function.Injective G ∧ a+c≥b ∧
      (∀ l k,I k≠tag (G l)) := by
  classical
  let bt (d : Fin b) : Bool := decide (∃ k,I k=tag d)
  let inside := (List.finRange b).filter bt
  let outside := (List.finRange b).filter (fun d=>!(bt d))
  have count : b=inside.length+outside.length := by
    have h := List.length_eq_countP_add_countP bt (l:=List.finRange b)
    have k : (fun d=>decide (bt d=false))=(fun d=>!(bt d)) := by
      funext d
      cases bt d <;> rfl
    simpa only [inside,outside,List.length_finRange,List.countP_eq_length_filter,Bool.not_eq_true,k] using h
  have ii : inside.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have oi : outside.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  let G l := outside.get l
  have gi : Function.Injective G := by
    intro l k e
    apply Fin.ext
    exact oi.eq_of_getElem_eq l.isLt k.isLt e
  have gOut l k : I k≠tag (G l) := by
    intro e
    have mem : G l∈outside := List.get_mem _ _
    have n := (List.mem_filter.mp mem).2
    have yes : bt (G l)=true := decide_eq_true ⟨k,e⟩
    simp only [yes,Bool.not_true,Bool.false_eq_true] at n
  have inside_exists l : ∃ k,I k=tag (inside.get l) := by
    have mem : inside.get l∈inside := List.get_mem _ _
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  let atI l := Classical.choose (inside_exists l)
  have atE l : I (atI l)=tag (inside.get l) := Classical.choose_spec (inside_exists l)
  have aa : Function.Injective atI := by
    intro l k e
    have h := ti ((atE l).symm.trans ((congrArg I e).trans (atE k)))
    exact Fin.ext (ii.eq_of_getElem_eq l.isLt k.isLt h)
  have pickJ := finExcept_covers i j (Ne.symm ij)
  obtain ⟨j',je⟩ := pickJ
  have hit l : ∃ w,finExcept i w=atI l := finExcept_covers _ _ (fun e=>ni _ (by rw [←e];exact atE l))
  let h l := Classical.choose (hit l)
  have he l : finExcept i (h l)=atI l := Classical.choose_spec (hit l)
  have hit' l : ∃ w,finExcept j' w=h l := finExcept_covers _ _ (fun e=>nj _ (by
    have k : atI l=j := (he l).symm.trans ((congrArg (finExcept i) e).trans je)
    rw [←k];exact atE l))
  let mini l := Classical.choose (hit' l)
  have me l : finExcept j' (mini l)=h l := Classical.choose_spec (hit' l)
  have mi : Function.Injective mini := by
    intro l k e
    apply aa
    exact (he l).symm.trans ((congrArg (finExcept i) ((me l).symm.trans
      ((congrArg (finExcept j') e).trans (me k)))).trans (he k))
  have le := fin_injective_length_le mini mi
  exact ⟨outside.length,G,gi,by omega,gOut⟩

set_option maxHeartbeats 12000000 in
theorem saturated_guard_circuit_at_most_one_foreign {n b u a : Nat}
    (N : Fin n→Fin (n+b)→R) (Ni : CoordinateIndependent N)
    (V : Fin u→Fin (n+b)→R) (Nv : ∀ i j,dot (N i) (V j)=0)
    (tag : Fin b→Fin u) (ti : Function.Injective tag)
    (Gi : CoordinateIndependent (fun j=>V (tag j)))
    (I : Fin (a+2)→Fin u)
    (SI : CoordinateIndependent (fun j=>V (I (omitFamilyIndex 0 j))))
    (out : ∀ t,(∀ j,I j≠t)→∀ j,dot (V (I j)) (V t)=0)
    (i j : Fin (a+2)) (ni : ∀ d,I i≠tag d) (nj : ∀ d,I j≠tag d) :
    i=j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,G,gi,card,go⟩ := circuit_two_foreign_slots_exterior_count I tag ti i j ne ni nj
  let T := fun k=>V (I (omitFamilyIndex 0 k))
  let B := joinVectors N T
  have bi : CoordinateIndependent B := AwgnFieldProjection.independent_orthogonal_join _ _ Ni SI (fun i j=>Nv i _)
  have bo i j : dot (B i) (V (tag (G j)))=0 :=
    Fin.addCases (motive:=fun i=>dot (B i) (V (tag (G j)))=0)
      (fun x=>by simpa only [B,joinVectors,Fin.addCases_left] using Nv x (tag (G j)))
      (fun x=>by simpa only [B,joinVectors,Fin.addCases_right,T] using
        (out _ (go j) (omitFamilyIndex 0 x))) i
  have dim := AwgnFieldProjection.ambient_dimension_bound _
    (AwgnFieldProjection.independent_orthogonal_join B (fun j=>V (tag (G j))) bi
      (independent_injective_owner_subframe _ Gi G gi) bo)
  omega

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
