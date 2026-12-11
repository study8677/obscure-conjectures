import AWGNGeneralTwelfthUniformSquare
import AWGNCompletionSquareRoot
import AWGNGeneralUpperPaper

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem twelfth_diagonal_all_scale_lower {r : Nat} (hr : 5≤r) (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→∀ X : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R,
      (∀ i,dot (X i) (X i)=1)→4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy realExp s X := by
  obtain ⟨T,hT,H⟩ := twelfth_diagonal_uniform_square_lower hr ε he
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


/-- The original twelfth diagonal, lower and upper, at all sufficiently large real scales. -/
theorem twelfth_diagonal_variational_squeeze (k : Nat) (hk : 3≤k) (ε : R) (he : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→
      (∀ X : Fin ((k+k)+12)→Fin (k+12)→R,(∀ i,dot (X i) (X i)=1)→
          4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp s X) ∧
      (∃ X : Fin ((k+k)+12)→Fin (k+12)→R,(∀ i,dot (X i) (X i)=1) ∧
          orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+ε) := by
  obtain ⟨A,ha,H⟩ := twelfth_diagonal_all_scale_lower (r:=k+2) (by omega) ε he
  have E : ((k+2)+(k+2))+8=(k+k)+12 := by omega
  have J : (k+2)-2=k := by omega
  have K : ((k+2)+2)+8=k+12 := by omega
  rw [E,J,K] at H
  obtain ⟨B,hb,U⟩ := square_free_upper_uniform_budget_general k 12 (by omega) ε he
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
