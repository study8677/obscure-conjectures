import AWGNThreeRayPlaneCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem positive_pair_cancellation_reverse {n : Nat} {X Y : Fin n→R}
    (P : PositivePairCancellation X Y) : PositivePairCancellation Y X := by
  obtain ⟨a,b,ap,bp,eq⟩ := P
  exact ⟨b,a,bp,ap,fun u=>by have h := eq u; grind only⟩

def PlanePairSupport {n f : Nat} (z : Fin 3→Fin n→R) (g : Fin 3→R) (y : Fin f→Fin n→R)
    (b e : Fin 3) : Prop :=
    g b=0 ∧ g e=0 ∧ PositivePairCancellation (z b) (z e) ∧
      (∀ j,j≠b→j≠e→dot (z b) (z j)=0 ∧ dot (z e) (z j)=0) ∧
      (∀ j,dot (z b) (y j)=0 ∧ dot (z e) (y j)=0)

theorem PlanePairSupport.reverse {n f : Nat} {z : Fin 3→Fin n→R} {g : Fin 3→R} {y : Fin f→Fin n→R}
    {b e : Fin 3} (P : PlanePairSupport z g y b e) : PlanePairSupport z g y e b := by
  obtain ⟨bz,ez,c,other,out⟩ := P
  exact ⟨ez,bz,positive_pair_cancellation_reverse c,(fun j h h'=>⟨(other j h' h).2,(other j h' h).1⟩),
    (fun j=>⟨(out j).2,(out j).1⟩)⟩

theorem plane_pair_support_explicit {n f : Nat} (z : Fin 3→Fin n→R) (g : Fin 3→R) (y : Fin f→Fin n→R)
    (b e : Fin 3) (ne : b≠e) (P : PlanePairSupport z g y b e) :
    PlanePairSupport z g y 0 1 ∨ PlanePairSupport z g y 0 2 ∨ PlanePairSupport z g y 1 2 := by
  have all : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  rcases all b with rfl|rfl|rfl <;> rcases all e with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact Or.inl P
  · exact Or.inr (Or.inl P)
  · exact Or.inl P.reverse
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr P)
  · exact Or.inr (Or.inl P.reverse)
  · exact Or.inr (Or.inr P.reverse)
  · exact (ne rfl).elim

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
