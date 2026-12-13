import AWGNIntermediateAllScales
import D21GeneralSequentialLower
import AWGNOrderedEnergyOptimum

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem intermediate_uniform_square_lower_given_sequence {k g : Nat} (hk : 3≤k)
    (lower : ∀ (X : Nat→Fin ((k+k)+g)→Fin (k+g)→R) (T : Nat→R) (K : R),
      DivergesPositively T → (∀ t,0<T t) → 0≤K →
      (∀ t i,dot (X t i) (X t i)=1) → (∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
        orderedTangentEnergy realExp (T t*T t) (X t)) : IntermediateUniformSquareLower k g := by
  intro ε he
  classical
  by_cases good : ∃ A:R,0<A ∧ ∀ T:R,A≤T→∀ X : Fin ((k+k)+g)→Fin (k+g)→R,
      (∀ i,dot (X i) (X i)=1)→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp (T*T) X
  · exact good
  · exfalso
    have bad (n : Nat) : ∃ T:R,(n:R)+1≤T ∧ ∃ X : Fin ((k+k)+g)→Fin (k+g)→R,
        (∀ i,dot (X i) (X i)=1) ∧ orderedTangentEnergy realExp (T*T) X<4*((k:R)*(k:R)-(k:R))-ε := by
      by_cases B : ∃ T:R,(n:R)+1≤T ∧ ∃ X : Fin ((k+k)+g)→Fin (k+g)→R,
          (∀ i,dot (X i) (X i)=1) ∧ orderedTangentEnergy realExp (T*T) X<4*((k:R)*(k:R)-(k:R))-ε
      · exact B
      · exfalso
        apply good
        refine ⟨(n:R)+1,by have H:=nat_real_nonnegative n;grind,fun T hT X hu=>?_⟩
        by_cases E : 4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp (T*T) X
        · exact E
        · exact False.elim (B ⟨T,hT,X,hu,by grind⟩)
    let T := fun n=>Classical.choose (bad n)
    have H n := Classical.choose_spec (bad n)
    let X := fun n=>Classical.choose (H n).2
    have P n := Classical.choose_spec (H n).2
    have hT : DivergesPositively T := by
      intro M
      obtain ⟨N,HN⟩ := natural_strictly_above_real M
      refine ⟨N,fun t ht=>?_⟩
      have E := nat_real_le ht
      have J := (H t).1
      grind
    have ht t : 0<T t := by
      have E := nat_real_nonnegative t
      have J := (H t).1
      grind
    have cap t i j (ne : i≠j) : (T t*T t)*dot (X t i) (X t j)≤(4*((k:R)*(k:R)-(k:R))) := by
      have E := tangent_score_le_total realExp (T t*T t) (X t) real_exp_nonnegative real_exp_tangent i j ne
      have G := (P t).2
      grind
    have K0 : 0≤(4*((k:R)*(k:R)-(k:R))) := by
      have E := nat_real_le (show 1≤k by omega)
      have F := AwgnFieldToolkit.mul_nonneg (nat_real_nonnegative (k))
        (show 0≤((k:Nat):R)-1 by grind)
      grind
    obtain ⟨N,Q⟩ := lower X T _ hT ht K0
      (fun t=>(P t).1) cap (ε/2) (by grind)
    have O := Q N (by omega)
    have U := (P N).2
    grind

theorem intermediate_uniform_square (k g : Nat) (hk : 3≤k) :
    IntermediateUniformSquareLower k g := by
  apply intermediate_uniform_square_lower_given_sequence hk
  have eq : (k+g)+k=(k+k)+g := by omega
  have G := AwgnD21.GeneralSequentialLower.sequential_tangent_lower (k+g) k (by omega)
  rw [eq] at G
  intro X T K hT ht hK hu cap
  exact G X T K hT ht hK hu cap realExp real_exp_nonnegative real_exp_tangent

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
