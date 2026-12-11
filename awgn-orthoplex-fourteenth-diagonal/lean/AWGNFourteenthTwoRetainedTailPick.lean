import AWGNFourteenthThreeRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

def twoRetainedOwners {q : Nat} (l r : Fin q) : Fin 2→Fin q := Fin.cases l (fun _ : Fin 1=>r)

theorem twoRetainedOwners_injective {q : Nat} {l r : Fin q} (lr : l≠r) :
    Function.Injective (twoRetainedOwners l r) := by
  intro a b eq
  have Z : ∀ (a b : Fin 2), (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) := by decide
  rcases Z a b with ⟨h|h,k|k⟩ <;> subst a <;> subst b
  · rfl
  · exact False.elim (lr eq)
  · exact False.elim (lr eq.symm)
  · rfl

def twoRetainedTailPick {q : Nat} (p : Fin q→Nat) (l r : Fin q) :
    Fin (p l+p r)→Sigma (fun i : Fin 2=>Fin (p (twoRetainedOwners l r i)+1)) :=
  Fin.addCases (fun a : Fin (p l)=>⟨0,a.succ⟩) (fun a : Fin (p r)=>⟨1,a.succ⟩)

theorem FourteenthLowFamilyLabelsSevenResidual.two_retained_tail_pick_independent {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (l r : Fin B.q)
    (lr : l≠r) :
    let J := twoRetainedOwners l r
    let pick := twoRetainedTailPick B.k l r
    CoordinateIndependent (fun u=>v (B.A (J (pick u).1) (pick u).2)) := by
  intro J pick
  let T := fun u=>v (B.A (J (pick u).1) (pick u).2)
  let TL := fun u : Fin (B.k l)=>v (B.A l u.succ)
  let TR := fun u : Fin (B.k r)=>v (B.A r u.succ)
  have tEq : T=joinVectors TL TR := by
    funext u
    exact Fin.addCases (motive:=fun u=>T u=joinVectors TL TR u)
      (fun u=>by
        have hk : pick (Fin.castAdd (B.k r) u)=⟨0,u.succ⟩ := Fin.addCases_left _
        rw [show T (Fin.castAdd (B.k r) u)=TL u by unfold T;rw [hk];rfl]
        simp only [joinVectors,Fin.addCases_left])
      (fun u=>by
        have hk : pick (Fin.natAdd (B.k l) u)=⟨1,u.succ⟩ := Fin.addCases_right _
        rw [show T (Fin.natAdd (B.k l) u)=TR u by unfold T;rw [hk];rfl]
        simp only [joinVectors,Fin.addCases_right]) u
  have ti : CoordinateIndependent T := tEq ▸
    AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent l) (B.tail_independent r)
      (fun a b=>B.ao l r lr a.succ b.succ)
  exact ti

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
