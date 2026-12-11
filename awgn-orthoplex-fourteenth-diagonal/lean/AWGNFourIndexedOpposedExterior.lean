import AWGNThreePlaneOpposedPairOrientation
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel)

def CompactIndexedOpposedPair {n d : Nat} (C : Fin n→Fin d→R) (g : Fin n→R) (i j : Fin n) : Prop :=
  g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ ∀ u,C i u+c*C j u=0

theorem CompactIndexedOpposedPair.swap {n d : Nat} {C : Fin n→Fin d→R} {g : Fin n→R} {i j : Fin n}
    (H : CompactIndexedOpposedPair C g i j) : CompactIndexedOpposedPair C g j i := by
  obtain ⟨iz,jz,c,cp,eq⟩ := H
  let u := (1:R)/c
  have up : 0<u := inverse_positive_of_positive _ cp
  have n : c≠0 := by grind only
  have m : u*c=1 := div_mul_cancel n
  refine ⟨jz,iz,u,up,fun l=>?_⟩
  have e := congrArg (fun x:R=>u*x) (eq l)
  grind only

def CompactIndexedOpposedExterior {n d f : Nat} (C : Fin n→Fin d→R) (g : Fin n→R)
    (y : Fin f→Fin d→R) (i j : Fin n) : Prop :=
  g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
    (∀ q,q≠i→q≠j→AwgnFieldProjection.dot (C i) (C q)=0 ∧ AwgnFieldProjection.dot (C j) (C q)=0) ∧
    (∀ q,AwgnFieldProjection.dot (C i) (y q)=0 ∧ AwgnFieldProjection.dot (C j) (y q)=0)

theorem CompactIndexedOpposedExterior.swap {n d f : Nat} {C : Fin n→Fin d→R} {g : Fin n→R}
    {y : Fin f→Fin d→R} {i j : Fin n} (H : CompactIndexedOpposedExterior C g y i j) :
    CompactIndexedOpposedExterior C g y j i := by
  obtain ⟨iz,jz,c,cp,eq,orth,fin⟩ := H
  have pair : CompactIndexedOpposedPair C g i j := ⟨iz,jz,c,cp,eq⟩
  obtain ⟨jz,iz,r,rp,re⟩ := pair.swap
  exact ⟨jz,iz,r,rp,re,fun q nj ni=>(orth q ni nj).symm,fun q=>(fin q).symm⟩

theorem four_indexed_opposed_exterior_orient {d f : Nat} {C : Fin 4→Fin d→R} {g : Fin 4→R}
    {y : Fin f→Fin d→R} (H : ∃ i j : Fin 4,i≠j ∧ CompactIndexedOpposedExterior C g y i j) :
      CompactIndexedOpposedExterior C g y 0 1 ∨ CompactIndexedOpposedExterior C g y 0 2 ∨
      CompactIndexedOpposedExterior C g y 0 3 ∨ CompactIndexedOpposedExterior C g y 1 2 ∨
      CompactIndexedOpposedExterior C g y 1 3 ∨ CompactIndexedOpposedExterior C g y 2 3 := by
  obtain ⟨i,j,ne,h⟩ := H
  have four : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h.swap
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inl h.swap)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.swap)))
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  · exact Or.inr (Or.inr (Or.inl h.swap))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.swap))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.swap)))))
  · exact (ne rfl).elim
theorem four_indexed_opposed_exterior_cover_orient {d f : Nat} {C : Fin 4→Fin d→R} {g : Fin 4→R}
    {y : Fin f→Fin d→R} (H : ∃ i j : Fin 4,i≠j ∧ (2≤i.val ∨ 2≤j.val) ∧ CompactIndexedOpposedExterior C g y i j) :
      CompactIndexedOpposedExterior C g y 0 2 ∨
      CompactIndexedOpposedExterior C g y 0 3 ∨ CompactIndexedOpposedExterior C g y 1 2 ∨
      CompactIndexedOpposedExterior C g y 1 3 ∨ CompactIndexedOpposedExterior C g y 2 3 := by
  obtain ⟨i,j,ne,cv,h⟩ := H
  have four : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact ((by decide : ¬ (2≤0 ∨ 2≤1)) cv).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact ((by decide : ¬ (2≤1 ∨ 2≤0)) cv).elim
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h.swap
  · exact Or.inr (Or.inr (Or.inl h.swap))
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  · exact Or.inr (Or.inl h.swap)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.swap)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.swap))))
  · exact (ne rfl).elim

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
