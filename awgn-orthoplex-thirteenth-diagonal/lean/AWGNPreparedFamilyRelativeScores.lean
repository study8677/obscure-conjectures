import AWGNPreparedBoundedCrossTarget
import AWGNPreparedTwoBlockRelativeScore
import AWGNSimplexCoveringCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 10000000 in
theorem prepared_block_family_relative_scores {m n d k f : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin k)→Fin (a i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin k)→Fin (a i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j u,F i≠A j u)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K)
    :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let Rf := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    let M : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
    let V : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (Rf t) (fun i=>Z t (F i))
    ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K := by
  intro U Rf M V
  have rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail (fun t=>dot (M t (Fin.castAdd f a)) (M t j))
        (fun t=>dot (V t (Fin.castAdd f a)) (V t j)) K) ?_ ?_ j
      · intro b ab
        simpa only [M,V,Fin.addCases_left] using two_prepared_blocks_relative_score W Z o good s sp K S
          (A a) (A b) (ag b) (aa b a (fun h=>ab (by rw [h]))) (fun t=>α t a) (fun t=>α t b)
          (fun t=>αp t b) (fun t=>αm t b) (P a) (P b)
      · intro b _
        simpa only [M,V,Fin.addCases_left,Fin.addCases_right] using (P a).external_relative (F b) (fg b) (fa b a)
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k a≠j→RelativeScoreTail (fun t=>dot (M t (Fin.natAdd k a)) (M t j))
        (fun t=>dot (V t (Fin.natAdd k a)) (V t j)) K) ?_ ?_ j
      · intro b _
        simpa only [M,V,Fin.addCases_left,Fin.addCases_right] using relative_score_tail_swap_dot _ _ _ _ K
          ((P b).external_relative (F a) (fg a) (fa a b))
      · intro b ab
        simpa only [M,V,Fin.addCases_right] using relative_identity_score
          (fun t=>cap t a b (fun h=>ab (congrArg (Fin.natAdd k) h)))
  exact rel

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
