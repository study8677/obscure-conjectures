import AWGNFourteenthRankFiveOpposedCoversLine
import AWGNIndependentTwoBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent joinVectors)

def threeRetainedOwners {q : Nat} (i j k : Fin q) : Fin 3→Fin q :=
  Fin.cases i (Fin.cases j (fun _ : Fin 1=>k))

theorem threeRetainedOwners_injective {q : Nat} {i j k : Fin q}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Function.Injective (threeRetainedOwners i j k) := by
  intro a b eq
  rcases (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a with rfl|rfl|rfl <;>
    rcases (by decide : ∀ b : Fin 3,b=0 ∨ b=1 ∨ b=2) b with rfl|rfl|rfl
  · rfl
  · exact False.elim (ij eq)
  · exact False.elim (ik eq)
  · exact False.elim (ij eq.symm)
  · rfl
  · exact False.elim (jk eq)
  · exact False.elim (ik eq.symm)
  · exact False.elim (jk eq.symm)
  · rfl

def threeRetainedTailPick {q : Nat} (p : Fin q→Nat) (i j k : Fin q) :
    Fin ((p i+p j)+p k)→Sigma (fun u : Fin 3=>Fin (p (threeRetainedOwners i j k u)+1)) :=
  entryJoin3 (fun a : Fin (p i)=>⟨0,a.succ⟩) (fun a : Fin (p j)=>⟨1,a.succ⟩)
    (fun a : Fin (p k)=>⟨2,a.succ⟩)

set_option maxHeartbeats 10000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_retained_tail_pick_independent {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let Q := threeRetainedOwners i j k
    let pick := threeRetainedTailPick B.k i j k
    CoordinateIndependent (fun u=>v (B.A (Q (pick u).1) (pick u).2)) := by
  intro Q pick
  let T := fun u : Fin (B.k i)=>v (B.A i u.succ)
  let U := fun u : Fin (B.k j)=>v (B.A j u.succ)
  let V := fun u : Fin (B.k k)=>v (B.A k u.succ)
  have eq : (fun u=>v (B.A (Q (pick u).1) (pick u).2))=entryJoin3 T U V := by
    funext a
    refine Fin.addCases (motive:=fun a=>v (B.A (Q (pick a).1) (pick a).2)=entryJoin3 T U V a) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>v (B.A (Q (pick (Fin.castAdd (B.k k) a)).1)
        (pick (Fin.castAdd (B.k k) a)).2)=entryJoin3 T U V (Fin.castAdd (B.k k) a)) ?_ ?_ a
      · intro a
        rw [show pick (Fin.castAdd (B.k k) (Fin.castAdd (B.k j) a))=⟨0,a.succ⟩ from entryJoin3_left _ _ _ a]
        rw [entryJoin3_left]
        rfl
      · intro a
        rw [show pick (Fin.castAdd (B.k k) (Fin.natAdd (B.k i) a))=⟨1,a.succ⟩ from entryJoin3_middle _ _ _ a]
        rw [entryJoin3_middle]
        rfl
    · intro a
      rw [show pick (Fin.natAdd (B.k i+B.k j) a)=⟨2,a.succ⟩ from entryJoin3_right _ _ _ a]
      rw [entryJoin3_right]
      rfl
  rw [eq]
  exact AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
      (fun a b=>B.ao i j ij a.succ b.succ)) (B.tail_independent k) (fun a b=>
      Fin.addCases (motive:=fun a=>dot (joinVectors T U a) (V b)=0)
        (fun a=>by simpa only [joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
        (fun a=>by simpa only [joinVectors,Fin.addCases_right] using B.ao j k jk a.succ b.succ) a)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
