import AWGNHistoryRetainedGuardPlaneRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel)

def CompactPlaneOpposedPair {d : Nat} (C : Fin 3→Fin d→R) (g : Fin 3→R) (i j : Fin 3) : Prop :=
  g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ ∀ u,C i u+c*C j u=0

theorem CompactPlaneOpposedPair.swap {d : Nat} {C : Fin 3→Fin d→R} {g : Fin 3→R} {i j : Fin 3}
    (H : CompactPlaneOpposedPair C g i j) : CompactPlaneOpposedPair C g j i := by
  obtain ⟨iz,jz,c,cp,eq⟩ := H
  let u := (1:R)/c
  have up : 0<u := inverse_positive_of_positive _ cp
  have n : c≠0 := by grind only
  have m : u*c=1 := div_mul_cancel n
  refine ⟨jz,iz,u,up,fun l=>?_⟩
  have e := congrArg (fun x:R=>u*x) (eq l)
  grind only

theorem three_plane_opposed_pair_orient {d : Nat} {C : Fin 3→Fin d→R} {g : Fin 3→R}
    (H : ∃ i j : Fin 3,i≠j ∧ CompactPlaneOpposedPair C g i j) :
    CompactPlaneOpposedPair C g 0 1 ∨ CompactPlaneOpposedPair C g 0 2 ∨ CompactPlaneOpposedPair C g 1 2 := by
  obtain ⟨i,j,ne,h⟩ := H
  have tri : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h.swap
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.swap)
  · exact Or.inr (Or.inr h.swap)
  · exact (ne rfl).elim

def CompactPlaneOpposedExterior {d f : Nat} (C : Fin 3→Fin d→R) (g : Fin 3→R)
    (y : Fin f→Fin d→R) (i j : Fin 3) : Prop :=
  g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
    (∀ q,q≠i→q≠j→AwgnFieldProjection.dot (C i) (C q)=0 ∧ AwgnFieldProjection.dot (C j) (C q)=0) ∧
    (∀ q,AwgnFieldProjection.dot (C i) (y q)=0 ∧ AwgnFieldProjection.dot (C j) (y q)=0)

theorem CompactPlaneOpposedExterior.swap {d f : Nat} {C : Fin 3→Fin d→R} {g : Fin 3→R}
    {y : Fin f→Fin d→R} {i j : Fin 3} (H : CompactPlaneOpposedExterior C g y i j) :
    CompactPlaneOpposedExterior C g y j i := by
  obtain ⟨iz,jz,c,cp,eq,orth,fin⟩ := H
  have pair : CompactPlaneOpposedPair C g i j := ⟨iz,jz,c,cp,eq⟩
  obtain ⟨jz,iz,r,rp,re⟩ := pair.swap
  exact ⟨jz,iz,r,rp,re,fun q nj ni=>(orth q ni nj).symm,fun q=>(fin q).symm⟩

theorem three_plane_opposed_exterior_orient {d f : Nat} {C : Fin 3→Fin d→R} {g : Fin 3→R}
    {y : Fin f→Fin d→R} (H : ∃ i j : Fin 3,i≠j ∧ CompactPlaneOpposedExterior C g y i j) :
      CompactPlaneOpposedExterior C g y 0 1 ∨ CompactPlaneOpposedExterior C g y 0 2 ∨
      CompactPlaneOpposedExterior C g y 1 2 := by
  obtain ⟨i,j,ne,h⟩ := H
  have tri : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h.swap
  · exact (ne rfl).elim
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.swap)
  · exact Or.inr (Or.inr h.swap)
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
