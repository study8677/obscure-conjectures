import AWGNFourRayPairSwap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)

def swapHeadFour (i : Fin 4) : Fin 4 := ⟨(i.val+2)%4,by omega⟩
theorem swap_head_four_invol (i : Fin 4) : swapHeadFour (swapHeadFour i)=i := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases E with E|E|E|E <;> subst i <;> decide

def generalSwapFourPairs {f : Nat} : Fin (4+f)→Fin (4+f) :=
  Fin.addCases (motive:=fun _=>Fin (4+f)) (fun i=>Fin.castAdd f (swapHeadFour i)) (Fin.natAdd 4)

theorem general_swap_four_pairs_involutive {f : Nat} (i : Fin (4+f)) :
    generalSwapFourPairs (generalSwapFourPairs i)=i := by
  refine Fin.addCases (motive:=fun i=>generalSwapFourPairs (generalSwapFourPairs i)=i) ?_ ?_ i
  · intro a
    simp only [generalSwapFourPairs,Fin.addCases_left,swap_head_four_invol]
  · intro a
    simp only [generalSwapFourPairs,Fin.addCases_right]

theorem general_swap_four_source {f : Nat} (i : Fin 2) :
    generalSwapFourPairs (triA (b:=2) (f:=f) i)=triB (a:=2) (b:=2) (f:=f) i := by
  simp only [generalSwapFourPairs,triA,triB,Fin.addCases_left]
  have E : swapHeadFour (Fin.castAdd 2 i)=Fin.natAdd 2 i := by
    have H : i=0 ∨ i=1 := by omega
    rcases H with H|H <;> subst i <;> decide
  rw [E]

theorem general_swap_four_receiver {f : Nat} (i : Fin 2) :
    generalSwapFourPairs (triB (a:=2) (b:=2) (f:=f) i)=triA (b:=2) (f:=f) i := by
  rw [←general_swap_four_source, general_swap_four_pairs_involutive]

theorem general_swap_four_residual {f : Nat} (i : Fin f) :
    generalSwapFourPairs (triF (a:=2) (b:=2) i)=triF (a:=2) (b:=2) i := by
  simp only [generalSwapFourPairs,triF,Fin.addCases_right]

theorem general_physical_pair_axes_swap {d f : Nat} (x y : Fin (4+f)→Fin d→R)
    (h : CoordinateIndependent (physicalAxis x y)) :
    CoordinateIndependent (physicalAxis (fun i=>x (generalSwapFourPairs i)) (fun i=>y (generalSwapFourPairs i))) :=
  coordinate_independent_reindex (physicalAxis x y) generalSwapFourPairs generalSwapFourPairs
    general_swap_four_pairs_involutive general_swap_four_pairs_involutive h

theorem general_physical_pair_residual_swap {d f : Nat} (x y : Fin (4+f)→Fin d→R)
    (h : CoordinateIndependent (physicalAxis x y)) (X : Fin d→R) :
    orthogonalResidual (physicalAxis (fun i=>x (generalSwapFourPairs i)) (fun i=>y (generalSwapFourPairs i)))
      (general_physical_pair_axes_swap x y h) X=orthogonalResidual (physicalAxis x y) h X :=
  orthogonal_residual_reindex (physicalAxis x y) generalSwapFourPairs generalSwapFourPairs
    general_swap_four_pairs_involutive general_swap_four_pairs_involutive h (general_physical_pair_axes_swap x y h) X

theorem general_physical_pair_scaled_profile_budget_swap {d f : Nat} (x y : Fin (4+f)→Fin d→R) (T : R) :
    let N := siteProfile (scaledCenter x y T)
    let Ns := siteProfile (scaledCenter (fun i=>x (generalSwapFourPairs i)) (fun i=>y (generalSwapFourPairs i)) T)
    finSum (fun i=>Ns i*Ns i)=finSum (fun i=>N i*N i) := by
  intro N Ns
  exact fin_sum_reindex generalSwapFourPairs generalSwapFourPairs general_swap_four_pairs_involutive general_swap_four_pairs_involutive (fun i=>N i*N i)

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
