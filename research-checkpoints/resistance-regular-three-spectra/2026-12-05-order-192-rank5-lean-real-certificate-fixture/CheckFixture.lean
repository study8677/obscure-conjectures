import ExactCertificateCore
import FixtureData

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace RankFiveRealFixture

open RankFiveCertificate

def rows : List Nat := List.range rowCount
def cols : List Nat := List.range columnCount

def a (i j : Nat) : Int :=
  ((matrix[i]?).getD #[])[j]?.getD 0

def b (i : Nat) : Int := rhs[i]?.getD 0
def y (i : Nat) : Int := multipliers[i]?.getD 0

theorem coefficientsNonnegative :
    ∀ j : Fin columnCount, 0 ≤ sumAt rows (fun i => y i * a i j.val) := by
  decide

theorem rhsNegative : sumAt rows (fun i => y i * b i) < 0 := by
  decide

theorem noScaledIntegerSolution
    (scale : Int) (hscale : 0 < scale)
    (x : Nat → Int) (hx : ∀ j ∈ cols, 0 ≤ x j)
    (hrow : ∀ i ∈ rows, rowEval cols (a i) x = scale * b i) :
    False := by
  apply weightedContradiction rows cols a (fun i => scale * b i) y x hx
  · intro i hi
    simp [hrow i hi]
  · intro j hj
    exact coefficientsNonnegative ⟨j, List.mem_range.mp hj⟩
  · have he : sumAt rows (fun i => y i * (scale * b i)) =
        scale * sumAt rows (fun i => y i * b i) := by
      rw [← sumMulLeft]
      apply sumCongr
      intro i _
      simp [Int.mul_left_comm]
    rw [he]
    exact Int.mul_neg_of_pos_of_neg hscale rhsNegative

end RankFiveRealFixture

#print axioms RankFiveRealFixture.noScaledIntegerSolution

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localNames := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localNames do
    for a in (← collectAxioms n) do
      unless permitted.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {localNames.size} local declarations."
