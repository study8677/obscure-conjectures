import AWGNTenthSevenRemainingMixedInventory
import AWGNTenthAfterSevenPairTriangleTwoRegular

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem pair_triangle_ordered_indices_of_two_sizes {A B : VectorBlock R 5}
    (h : A.count=2 ∧ B.count=3 ∨ A.count=3 ∧ B.count=2) :
    ∃ idx : Fin 2→Fin [A,B].length,Function.Injective idx ∧
      ∀ i,([A,B].get (idx i)).count=pairTriangleArity i := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨(fun i=>i),(fun _ _ e=>e),?_⟩
    intro i
    refine Fin.cases (motive:=fun i=>(([A,B]).get i).count=pairTriangleArity i) a ?_ i
    intro j
    obtain rfl : j=(0:Fin 1) := Fin.ext (by change j.val=0;have H:=j.isLt;change j.val<1 at H;omega)
    exact b
  · refine ⟨other_polar_label,?_,?_⟩
    · intro i j e
      have oo : ∀ i : Fin 2,other_polar_label (other_polar_label i)=i := by decide
      simpa only [oo] using congrArg other_polar_label e
    · intro i
      refine Fin.cases (motive:=fun i=>(([A,B]).get (other_polar_label i)).count=pairTriangleArity i) b ?_ i
      intro j
      obtain rfl : j=(0:Fin 1) := Fin.ext (by change j.val=0;have H:=j.isLt;change j.val<1 at H;omega)
      exact a

theorem codim_five_remaining_seven_has_one_guard {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ort : L.Pairwise orthogBlocks)
    (pos : ∀ b∈L,0<b.count) (height : countSites L=7)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=countSites L))
    (old : ¬(C.singularCount=3 ∧ C.regularBlocks=[] ∧
        ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2))
    (new : ¬(C.singularCount=3 ∧ countSites C.regularBlocks=1 ∧ ∀ B∈C.singularBlocks,B.count=2))
    (removed : ¬(C.singularCount=2 ∧ countSites C.regularBlocks=3 ∧ ∀ B∈C.singularBlocks,B.count=2))
    (triangle : ¬(countSites C.regularBlocks=2 ∧
      ∃ idx : Fin 2→Fin C.singularBlocks.length,Function.Injective idx ∧ ∀ i,(C.singularBlocks.get (idx i)).count=pairTriangleArity i)) :
    C.singularCount=2 ∧ countSites C.regularBlocks=1 ∧
      ∃ A B,C.singularBlocks=[A,B] ∧
        (A.count=2 ∧ B.count=4 ∨ A.count=4 ∧ B.count=2 ∨ A.count=3 ∧ B.count=3) := by
  obtain ⟨sc,A,B,e,parts⟩ := codim_five_remaining_seven_has_mixed_sizes C ort pos height nsp old new removed
  rcases parts with ⟨part,r⟩|⟨part,r⟩
  · exfalso
    apply triangle
    refine ⟨r,?_⟩
    have E : ∃ idx : Fin 2→Fin C.singularBlocks.length,Function.Injective idx ∧
      ∀ i,(C.singularBlocks.get (idx i)).count=pairTriangleArity i := by
      generalize C.singularBlocks=S at e ⊢
      subst S
      exact pair_triangle_ordered_indices_of_two_sizes part
    exact E
  · exact ⟨sc,r,A,B,e,part⟩

end AwgnFieldProjection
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
