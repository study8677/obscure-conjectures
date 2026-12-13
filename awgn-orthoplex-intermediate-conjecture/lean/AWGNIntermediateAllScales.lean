import AWGNCompletionSquareRoot
import AWGNGeneralUpperPaper

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

def IntermediateUniformSquareLower (k g : Nat) : Prop :=
  ∀ ε : R,0<ε→∃ T:R,0<T ∧ ∀ t:R,T≤t→∀ X : Fin ((k+k)+g)→Fin (k+g)→R,
    (∀ i,dot (X i) (X i)=1)→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp (t*t) X

theorem intermediate_all_scale_lower_given_uniform {k g : Nat}
    (uniform : IntermediateUniformSquareLower k g) (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→∀ X : Fin ((k+k)+g)→Fin (k+g)→R,
      (∀ i,dot (X i) (X i)=1)→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp s X := by
  obtain ⟨T,hT,H⟩ := uniform ε he
  refine ⟨T*T,AwgnFieldToolkit.mul_pos hT hT,fun s hs X hX=>?_⟩
  have s0 : 0≤s := by have P:=AwgnFieldToolkit.mul_pos hT hT;grind
  obtain ⟨u,u0,eq⟩ := nonnegative_real_is_square s s0
  have Tu : T≤u := by
    by_cases B : T≤u
    · exact B
    · have P := AwgnFieldToolkit.mul_pos (show 0<T-u by grind) (show 0<T+u by grind)
      grind
  have G := H u Tu X hX
  rwa [eq] at G


/-- The full intermediate orthoplex range, lower and upper, at all sufficiently large real scales. -/
theorem intermediate_variational_squeeze_given_uniform (k g : Nat) (hg : 1≤g)
    (uniform : IntermediateUniformSquareLower k g) (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→
      (∀ X : Fin ((k+k)+g)→Fin (k+g)→R,(∀ i,dot (X i) (X i)=1)→
          4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp s X) ∧
      (∃ X : Fin ((k+k)+g)→Fin (k+g)→R,(∀ i,dot (X i) (X i)=1) ∧
          orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+ε) := by
  obtain ⟨A,ha,H⟩ := intermediate_all_scale_lower_given_uniform uniform ε he
  obtain ⟨B,hb,U⟩ := square_free_upper_uniform_budget_general k g hg ε he
  exact ⟨A+B,by grind,fun s hs=>⟨H s (by grind),U s (by grind)⟩⟩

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
